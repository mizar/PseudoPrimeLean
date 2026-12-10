param([string]$OutputDirectory)

$ErrorActionPreference = 'Stop'
$project = Split-Path -Parent (Split-Path -Parent $PSScriptRoot)
if (!$OutputDirectory) {
    $OutputDirectory = Join-Path $project '.tmp/mr-paper-lean-audit'
}
$output = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($OutputDirectory)
$null = New-Item -ItemType Directory -Path $output -Force
$manifestPath = Join-Path $project 'ComparatorChallenges/PrimeMillerRabinWitness/PrimeMillerRabinWitnessCriterion.json'
$challenge = Get-Content -Raw -LiteralPath $manifestPath | ConvertFrom-Json
if (!$challenge.solution_module -or !$challenge.theorem_names) {
    throw 'The Comparator manifest must specify the solution module and the criterion names.'
}
$target = $challenge.solution_module.Replace('.', '/') + '.lean'
$criteria = @($challenge.theorem_names)

Push-Location -LiteralPath $project
try {
    $revision = git rev-parse HEAD
    if ($LASTEXITCODE -ne 0) { throw 'Could not read the source revision.' }
    $sourceStatus = @(git status --porcelain=v1 --untracked-files=all)
    if ($LASTEXITCODE -ne 0) { throw 'Could not identify working tree changes.' }
    $mathlib = (Get-Content -Raw -LiteralPath 'lake-manifest.json' | ConvertFrom-Json).packages |
        Where-Object { $_.name -eq 'mathlib' }
    if (!$mathlib.rev) { throw 'No mathlib revision in lake-manifest.json.' }
    $leanVersion = lake env lean --version
    if ($LASTEXITCODE -ne 0) { throw 'Could not read the Lean version.' }
    $auditSource = Join-Path $output 'PaperAxioms.lean'
    $auditLines = @('module', '', "import $($challenge.solution_module)", '') +
        @($criteria | ForEach-Object { "#print axioms $_" })
    Set-Content -LiteralPath $auditSource -Value $auditLines -Encoding utf8

    [ordered]@{
        startedUtc = [DateTimeOffset]::UtcNow.ToString('o')
        revision = $revision
        workingTreeChanges = $sourceStatus
        leanToolchain = (Get-Content -Raw -LiteralPath 'lean-toolchain').Trim()
        leanVersion = $leanVersion
        lakeManifestSha256 = (Get-FileHash -LiteralPath 'lake-manifest.json').Hash
        mathlibRevision = $mathlib.rev
        operatingSystem = [System.Runtime.InteropServices.RuntimeInformation]::OSDescription
        leanNumThreads = $env:LEAN_NUM_THREADS
        lakeBuildMode = 'incremental'
        buildArguments = @('build', $target)
        auditArguments = @('env', 'lean', $auditSource)
        criteria = $criteria
    } | ConvertTo-Json -Depth 4 | Set-Content -LiteralPath (Join-Path $output 'environment.json') -Encoding utf8

    $auditLog = Join-Path $output 'axioms.log'
    Set-Content -LiteralPath $auditLog -Value '' -Encoding utf8
    & lake build $target 2>&1 | Tee-Object -FilePath (Join-Path $output 'build.log')
    if ($LASTEXITCODE -ne 0) { throw "Comparator build failed with exit code $LASTEXITCODE." }
    $audit = & lake env lean $auditSource 2>&1 | Tee-Object -FilePath $auditLog
    $auditExit = $LASTEXITCODE
    $audit | Write-Output
    if ($auditExit -ne 0) { throw "Lean axiom audit failed with exit code $auditExit." }

    $auditText = $audit -join "`n"
    foreach ($criterion in $criteria) {
        $axiomHeader = [regex]::Escape("'$criterion' depends on axioms:")
        $axiomSet = '\[propext,\s+Classical\.choice,\s+Quot\.sound\]'
        if ($auditText -cnotmatch "(?m)^${axiomHeader}\s+$axiomSet\r?$") {
            throw "Unexpected axiom output for $criterion."
        }
    }
    Write-Output "Verified $($criteria.Count) criteria. Logs saved to $output."
}
finally {
    Pop-Location
}
