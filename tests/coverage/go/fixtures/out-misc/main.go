package main

import (
	"example.com/dep"
	"example.com/fx/hit"
	"example.com/fx/util"
)

func Local() { hit.H("main.go Local") }

func main() {
	dep.Do() // @ vendor-1 Do=exact
	util.F() // @ nested-1 util/util.go+F=exact nested/util/util.go+F=absent
	Plat() // @ build-1 plat_darwin.go+Plat=listed plat_linux.go+Plat=listed build-2 plat_ignore.go+Plat=absent
	var g Gen
	g.Made() // @ generated-1 Gen.Made=exact
	Local() // @ testdata-1 main.go+Local=exact testdata/td.go+Local=absent _skip/skip.go+Local=absent
}
