module gosuda.org/pqc/test/diffuzz

go 1.26.0

require (
	gosuda.org/pqc v0.0.0
	gosuda.org/pqc/conservative v0.0.0
)

require golang.org/x/sys v0.51.0 // indirect

replace gosuda.org/pqc => ../..

replace gosuda.org/pqc/conservative => ../../conservative
