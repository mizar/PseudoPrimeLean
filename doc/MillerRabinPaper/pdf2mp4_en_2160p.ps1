Push-Location $PSScriptRoot

docker run -t --rm -v ${PWD}:/opt/work mizarjp/slideconverters pdf2unaslides_2160p MR_Paper_EN

Pop-Location
