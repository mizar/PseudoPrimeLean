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
        $previousState = $null
        $stable = $false
        for ($pass = 1; $pass -le 5; $pass++) {
            & $lualatex -interaction=nonstopmode -halt-on-error -file-line-error "-output-directory=$output" "$source"
            if ($LASTEXITCODE -ne 0) {
                throw "$edition LuaLaTeX pass $pass failed with exit code $LASTEXITCODE."
            }

            $state = @('aux', 'toc', 'out', 'pdef', 'pmain', 'pthm', 'plem', 'pprop', 'pcor', 'pex') | ForEach-Object {
                $path = Join-Path $output "$name.$_"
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
    }
}
finally {
    $env:TEXMFCACHE = $previousCache
    $env:openout_any = $previousOpenout
    Pop-Location
}
