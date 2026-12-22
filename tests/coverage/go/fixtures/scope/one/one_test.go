package one_test

import (
	"testing"

	"example.com/fx/one"
)

func helper() {}

func TestRun(t *testing.T) {
	helper() // @ package-clause-1 one/one.go+helper=absent
	one.Run() // @ package-clause-1 one/one.go+Run=exact
}
