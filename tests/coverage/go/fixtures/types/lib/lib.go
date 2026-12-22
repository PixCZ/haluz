package lib

import "example.com/fx/hit"

type Q struct{}

func (Q) M() { hit.H("Q.M") }

type Base struct{}

func (Base) Promoted() { hit.H("Base.Promoted") }
