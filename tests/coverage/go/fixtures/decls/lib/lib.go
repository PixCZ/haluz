package lib

import "example.com/fx/hit"

type Q struct{}

func (Q) M() { hit.H("Q.M") }
