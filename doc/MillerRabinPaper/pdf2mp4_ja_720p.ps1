Push-Location $PSScriptRoot

docker run -t --rm -v ${PWD}:/opt/work mizarjp/slideconverters pdf2unaslides_720p MR_Paper_JA

Pop-Location
