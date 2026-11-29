param(
    [string] $MarpCli,
    [string] $OutputDirectory
)

$projectRoot = Split-Path -Parent $PSScriptRoot
$inputFile = Join-Path $projectRoot 'ComparatorChallenges/PrimeMillerRabinWitness/PrimeMillerRabinWitnessCriterion.md'

# The current deck describes the base-nine and 9090/33659 criteria.
if (-not $OutputDirectory) {
    $OutputDirectory = Split-Path -Parent $inputFile
}
New-Item -ItemType Directory -Force -Path $OutputDirectory -ErrorAction Stop | Out-Null
$outputFile = Join-Path $OutputDirectory 'PrimeMillerRabinWitnessCriterion.png'
$marpArgs = @('--images', 'png', $inputFile, '--html', '--allow-local-files', '--image-scale', '2', '-o', $outputFile)

if ($MarpCli) {
    & $MarpCli @marpArgs
} else {
    & npx -y '@marp-team/marp-cli' @marpArgs
}
exit $LASTEXITCODE
