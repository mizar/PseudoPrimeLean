param(
    [string]$OutputDirectory,
    [ValidateSet('JA', 'EN', 'Both')]
    [string]$Language = 'JA'
)

$ErrorActionPreference = 'Stop'
$lualatex = (Get-Command lualatex -CommandType Application).Source
$languages = if ($Language -eq 'Both') { @('JA', 'EN') } else { @($Language) }
if (!$OutputDirectory) {
    $project = Split-Path -Parent (Split-Path -Parent $PSScriptRoot)
    $OutputDirectory = Join-Path $project '.tmp/mr-paper-build'
}
$outputRoot = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($OutputDirectory)
$previousCache = $env:TEXMFCACHE
$previousOpenout = $env:openout_any

Push-Location -LiteralPath $PSScriptRoot
try {
    if (!$env:TEXMFCACHE) {
        $cache = Join-Path $outputRoot 'texmf-cache'
        $null = New-Item -ItemType Directory -Path $cache -Force
        $env:TEXMFCACHE = $cache
    }
    if (!$env:openout_any) {
        # TeX Live must open the absolute output path and the cache under .tmp.
        $env:openout_any = 'a'
    }
    foreach ($edition in $languages) {
        $output = if ($Language -eq 'Both' -or $edition -eq 'EN') {
            Join-Path $outputRoot $edition.ToLowerInvariant()
        } else { $outputRoot }
        $null = New-Item -ItemType Directory -Path $output -Force
        $name = "MR_Paper_$edition"
        $source = "$($edition.ToLowerInvariant())/$name.tex"
        # A cancelled LuaTeX job can remove <jobname>.pdf in the source directory
        # even with -output-directory. Keep the job name distinct from the release.
        $job = "working-$name"
        $auxiliary = @('aux', 'toc', 'out', 'pdef', 'pmain', 'pthm', 'plem', 'pprop', 'pcor', 'pex')
        # An interrupted pass can leave a partial \@writefile command in the
        # scratch .aux. Start from the last successful pass or an empty file.
        foreach ($extension in $auxiliary) {
            $saved = Join-Path $output "$name.$extension"
            $scratch = Join-Path $output "$job.$extension"
            if (Test-Path -LiteralPath $saved -PathType Leaf) {
                Copy-Item -LiteralPath $saved -Destination $scratch -Force
            } elseif (Test-Path -LiteralPath $scratch -PathType Leaf) {
                Clear-Content -LiteralPath $scratch
            }
        }
        $previousState = $null
        $stable = $false
        for ($pass = 1; $pass -le 5; $pass++) {
            & $lualatex -interaction=nonstopmode -halt-on-error -file-line-error `
                "-jobname=$job" "-output-directory=$output" "$source"
            if ($LASTEXITCODE -ne 0) {
                throw "$edition LuaLaTeX pass $pass failed with exit code $LASTEXITCODE. See $job.log."
            }

            $state = $auxiliary | ForEach-Object {
                $path = Join-Path $output "$job.$_"
                if (Test-Path -LiteralPath $path) {
                    (Get-FileHash -LiteralPath $path).Hash
                } else {
                    'missing'
                }
            }
            $state = $state -join ':'
            if ($state -eq $previousState) {
                $stable = $true
                break
            }
            $previousState = $state
        }
        if (!$stable) {
            throw "$edition LuaLaTeX references and table of contents did not stabilize."
        }

        # The first pass can legitimately have unresolved references. Check the final pass.
        $log = Get-Content -Raw -LiteralPath (Join-Path $output "$job.log")
        if ($log -match 'There were undefined (?:references|citations)|There were multiply-defined labels|(?:Citation|Reference) .{1,200} undefined') {
            throw "$edition still has unresolved or multiply defined references. See $job.log."
        }
        if ($log -match 'Float too large for page|Overfull \\[hv]box|Missing character:') {
            throw "$edition contains an oversized element or a missing glyph. See $job.log."
        }
        $aux = Get-Content -Raw -LiteralPath (Join-Path $output "$job.aux")
        $definitions = [regex]::Matches($aux, '\\bibcite\{([^}]+)\}') |
            ForEach-Object { $_.Groups[1].Value }
        $cited = [regex]::Matches($aux, '\\citation\{([^}]+)\}') |
            ForEach-Object { $_.Groups[1].Value -split ',' } |
            ForEach-Object { $_.Trim() } | Sort-Object -Unique -CaseSensitive
        $missing = @($cited | Where-Object { $definitions -cnotcontains $_ })
        $duplicates = @($definitions | Group-Object -CaseSensitive | Where-Object { $_.Count -gt 1 })
        if (!$cited -or $missing.Count -or $duplicates.Count) {
            throw "$edition citation check failed. Missing [$($missing -join ', ')]. Duplicate [$($duplicates.Name -join ', ')]."
        }
        # Publish the PDF last, after the numbered references have stabilized.
        foreach ($extension in ($auxiliary + @('log', 'pdf'))) {
            $workingFile = Join-Path $output "$job.$extension"
            if ($extension -eq 'pdf' -or (Test-Path -LiteralPath $workingFile)) {
                Copy-Item -LiteralPath $workingFile -Destination (Join-Path $output "$name.$extension") -Force
            }
        }
        Write-Output "$edition final pass resolved all $($cited.Count) cited keys."
    }
}
finally {
    $env:TEXMFCACHE = $previousCache
    $env:openout_any = $previousOpenout
    Pop-Location
}
