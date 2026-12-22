package one

import "example.com/fx/hit"

func Run() { hit.H("one/one.go Run") }

func helper() { hit.H("one/one.go helper") }

// Use keeps helper used.
func Use() { helper() }

func min(a, b int) int { hit.H("min"); return a }

// Small uses the package's own min.
func Small() int {
	return min(1, 2) // @ predeclared-1 min=exact
}
