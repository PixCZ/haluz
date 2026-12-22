package liba

import (
	"fmt"
	"runtime"
)

func Hello() {
	_, f, l, _ := runtime.Caller(1)
	fmt.Printf("HIT liba/liba.go Hello %s:%d\n", f, l)
}
