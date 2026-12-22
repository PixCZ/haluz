// Package hit prints which body ran and from which call site, for check.py.
package hit

import (
	"fmt"
	"runtime"
)

// H prints the id of the running body and the file:line of its caller.
func H(id string) {
	_, f, l, _ := runtime.Caller(2)
	fmt.Printf("HIT %s %s:%d\n", id, f, l)
}
