//! Cross-language matrix: one scenario written in every language, checked with the same queries.
//!
//! Each fixture defines `Storage` (instance `save`, static `create`), an unrelated `Other` with
//! its own `save`, a free function, and a caller that reaches them through a parameter (1), a
//! local (3, 8), a field (4), a static call (5), a direct call (6) and a module path (7). The
//! numeric argument tags each call so checks can name it by snippet.

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

use haluz::resolve::{ExploreRequest, explore_structured};

/// `Has(query, snippet, tag)`: a listed call whose snippet contains `snippet` has `tag` in its
/// `[...]` label. `Not(query, snippet, tag)`: no listed call matches both. `Def(query, text)`:
/// the Defs section mentions `text`. `InTests(query, snippet)`: the call is listed under tests.
enum Check {
    InTests(&'static str, &'static str),
    Has(&'static str, &'static str, &'static str),
    Not(&'static str, &'static str, &'static str),
    Def(&'static str, &'static str),
    /// Anywhere in the output (callees, notes), present or absent.
    Out(&'static str, &'static str),
    NoOut(&'static str, &'static str),
}
use Check::{Def, Has, InTests, NoOut, Not, Out};

struct Case {
    lang: &'static str,
    files: &'static [(&'static str, &'static str)],
    checks: &'static [Check],
}

const CASES: &[Case] = &[
    Case {
        lang: "rust",
        files: &[(
            "src/main.rs",
            r#"pub struct Storage;
pub struct Other;
impl Storage {
    pub fn create(n: i32) -> Storage { Storage }
    pub fn save(&self, n: i32) {}
}
impl Other {
    pub fn save(&self, n: i32) {}
}
pub fn write_atomic(n: i32) {}
mod storage {
    pub fn write_atomic(n: i32) {}
}
pub struct Service { store: Storage }
impl Service {
    fn go(&self) { self.store.save(4); }
}
pub fn run(s: Storage, o: Other, storage: Other) {
    s.save(1);
    o.save(2);
    let x = Storage::create(5);
    x.save(3);
    let y = Storage {};
    y.save(8);
    write_atomic(6);
    crate::storage::write_atomic(7);
}
#[test]
fn saves() {
    write_atomic(9);
}
"#,
        )],
        checks: &[
            Has("Storage.save", "s.save(1)", "exact: Storage"),
            Has("Storage.save", "x.save(3)", "exact: Storage"),
            Has("Storage.save", "y.save(8)", "exact: Storage"),
            Has("Storage.save", "store.save(4)", "exact: Storage"),
            Not("Storage.save", "o.save(2)", ""),
            Has("Storage.create", "create(5)", "exact"),
            Has("write_atomic", "write_atomic(6)", "exact"),
            Has("write_atomic", "storage::write_atomic(7)", "exact: direct"),
            InTests("write_atomic", "write_atomic(9)"),
            Def("src/main.rs", "Service"),
            Def("src/main.rs", "write_atomic"),
        ],
    },
    Case {
        lang: "java",
        files: &[(
            "App.java",
            r#"class Storage {
    static Storage create(int n) { return new Storage(); }
    void save(int n) {}
}
class Other {
    void save(int n) {}
}
class Util {
    static void writeAtomic(int n) {}
}
class Service {
    private Storage store;
    void go() { this.store.save(4); }
}
class App {
    void run(Storage s, Other o) {
        s.save(1);
        o.save(2);
        Storage x = Storage.create(5);
        x.save(3);
        var y = new Storage();
        y.save(8);
        Util.writeAtomic(6);
        app.Util.writeAtomic(7);
    }
}
"#,
        )],
        checks: &[
            Has("Storage.save", "s.save(1)", "exact: Storage"),
            Has("Storage.save", "x.save(3)", "exact: Storage"),
            Has("Storage.save", "y.save(8)", "exact: Storage"),
            Has("Storage.save", "store.save(4)", "exact: Storage"),
            Not("Storage.save", "o.save(2)", ""),
            Has("Storage.create", "create(5)", "exact: Storage"),
            Has("Util.writeAtomic", "Util.writeAtomic(6)", "exact: Util"),
            Has("writeAtomic", "app.Util.writeAtomic(7)", ""),
            Def("App.java", "Service"),
            Def("App.java", "writeAtomic"),
        ],
    },
    Case {
        lang: "kotlin",
        files: &[(
            "App.kt",
            r#"class Storage {
    companion object {
        fun create(n: Int): Storage = Storage()
    }
    fun save(n: Int) {}
}
class Other {
    fun save(n: Int) {}
}
fun writeAtomic(n: Int) {}
class Service(private val store: Storage) {
    fun go() { this.store.save(4) }
}
fun run(s: Storage, o: Other) {
    s.save(1)
    o.save(2)
    val x = Storage.create(5)
    x.save(3)
    val y = Storage()
    y.save(8)
    writeAtomic(6)
}
"#,
        )],
        checks: &[
            Has("Storage.save", "s.save(1)", "exact: Storage"),
            Has("Storage.save", "x.save(3)", "exact: Storage"),
            Has("Storage.save", "y.save(8)", "exact: Storage"),
            Has("Storage.save", "store.save(4)", "exact: Storage"),
            Not("Storage.save", "o.save(2)", ""),
            Has("Storage.create", "create(5)", "exact: Storage"),
            Has("writeAtomic", "writeAtomic(6)", "exact: direct"),
            Def("App.kt", "Service"),
            Def("App.kt", "create"),
        ],
    },
    Case {
        lang: "scala",
        files: &[(
            "App.scala",
            r#"class Storage {
  def save(n: Int): Unit = {}
}
object Storage {
  def create(n: Int): Storage = new Storage()
}
class Other {
  def save(n: Int): Unit = {}
}
object Util {
  def writeAtomic(n: Int): Unit = {}
}
class Service(store: Storage) {
  def go(): Unit = { this.store.save(4) }
}
object App {
  def run(s: Storage, o: Other): Unit = {
    s.save(1)
    o.save(2)
    val x = Storage.create(5)
    x.save(3)
    val y = new Storage()
    y.save(8)
    Util.writeAtomic(6)
  }
}
"#,
        )],
        checks: &[
            Has("Storage.save", "s.save(1)", "exact: Storage"),
            Has("Storage.save", "x.save(3)", "exact: Storage"),
            Has("Storage.save", "y.save(8)", "exact: Storage"),
            Has("Storage.save", "store.save(4)", "exact: Storage"),
            Not("Storage.save", "o.save(2)", ""),
            Has("Storage.create", "create(5)", "exact: Storage"),
            Has("Util.writeAtomic", "writeAtomic(6)", "exact: Util"),
            Def("App.scala", "Service"),
            Def("App.scala", "writeAtomic"),
        ],
    },
    Case {
        lang: "csharp",
        files: &[(
            "App.cs",
            r#"namespace App {
class Storage {
    public static Storage Create(int n) { return new Storage(); }
    public void Save(int n) {}
}
class Other {
    public void Save(int n) {}
}
static class Util {
    public static void WriteAtomic(int n) {}
}
class Service {
    private Storage store;
    void Go() { this.store.Save(4); }
}
class Program {
    void Run(Storage s, Other o) {
        s.Save(1);
        o.Save(2);
        var x = Storage.Create(5);
        x.Save(3);
        var y = new Storage();
        y.Save(8);
        Util.WriteAtomic(6);
        App.Util.WriteAtomic(7);
    }
}
}
"#,
        )],
        checks: &[
            Has("Storage.Save", "s.Save(1)", "exact: Storage"),
            Has("Storage.Save", "x.Save(3)", "exact: Storage"),
            Has("Storage.Save", "y.Save(8)", "exact: Storage"),
            Has("Storage.Save", "store.Save(4)", "exact: Storage"),
            Not("Storage.Save", "o.Save(2)", ""),
            Has("Storage.Create", "Create(5)", "exact: Storage"),
            Has("Util.WriteAtomic", "Util.WriteAtomic(6)", "exact: Util"),
            Has("WriteAtomic", "App.Util.WriteAtomic(7)", ""),
            Def("App.cs", "Service"),
            Def("App.cs", "WriteAtomic"),
        ],
    },
    Case {
        lang: "vb",
        files: &[(
            "App.vb",
            r#"Namespace App
Class Storage
    Public Shared Function Create(n As Integer) As Storage
        Return New Storage()
    End Function
    Public Sub Save(n As Integer)
    End Sub
End Class
Class Other
    Public Sub Save(n As Integer)
    End Sub
End Class
Module Util
    Public Sub WriteAtomic(n As Integer)
    End Sub
End Module
Class Service
    Private store As Storage
    Sub Go()
        Me.store.Save(4)
    End Sub
End Class
Class Program
    Sub Run(s As Storage, o As Other)
        s.Save(1)
        o.Save(2)
        Dim x = Storage.Create(5)
        x.Save(3)
        Dim y As New Storage()
        y.Save(8)
        WriteAtomic(6)
        Util.WriteAtomic(7)
    End Sub
End Class
End Namespace
"#,
        )],
        checks: &[
            Has("Storage.Save", "s.Save(1)", "exact: Storage"),
            Has("Storage.Save", "x.Save(3)", "exact: Storage"),
            Has("Storage.Save", "y.Save(8)", "exact: Storage"),
            Has("Storage.Save", "store.Save(4)", "exact: Storage"),
            Not("Storage.Save", "o.Save(2)", ""),
            Has("Storage.Create", "Create(5)", "exact: Storage"),
            Has("WriteAtomic", "WriteAtomic(6)", "exact"),
            Has("WriteAtomic", "Util.WriteAtomic(7)", "exact"),
            Def("App.vb", "Service"),
            Def("App.vb", "WriteAtomic"),
        ],
    },
    Case {
        lang: "go",
        files: &[
            (
                "main.go",
                r#"package main

import "example.com/app/storage"

type Storage struct{}

func NewStorage(n int) *Storage { return &Storage{} }
func (s *Storage) Save(n int)   {}

type Other struct{}

func (o *Other) Save(n int) {}
func writeAtomic(n int)     {}

type Service struct {
	store  *Storage
	all    []*Storage
	byName map[string]*Storage
}

func (svc *Service) All() []*Storage { return svc.all }

func (svc *Service) Go() {
	svc.store.Save(4)
	for _, e := range svc.all {
		e.Save(10)
	}
	for _, e := range svc.All() {
		e.Save(11)
	}
	for _, e := range svc.byName {
		e.Save(12)
	}
	for _, o := range []*Other{} {
		o.Save(13)
	}
}

func run(s *Storage, o *Other) {
	s.Save(1)
	o.Save(2)
	x := NewStorage(5)
	x.Save(3)
	y := &Storage{}
	y.Save(8)
	writeAtomic(6)
	storage.WriteAtomic(7)
	st, _ := storage.New(1)
	st.Close(16)
}
"#,
            ),
            (
                "storage/storage.go",
                "package storage\n\nfunc WriteAtomic(n int) {}\n\ntype Store struct{}\n\nfunc New(n int) (*Store, error) { return &Store{}, nil }\nfunc (s *Store) Close(n int) {}\n",
            ),
        ],
        checks: &[
            Has("Storage.Save", "s.Save(1)", "exact: Storage"),
            Has("Storage.Save", "x.Save(3)", "exact: Storage"),
            Has("Storage.Save", "y.Save(8)", "exact: Storage"),
            Has("Storage.Save", "store.Save(4)", "exact: Storage"),
            Has("Storage.Save", "e.Save(10)", "exact: Storage (element)"),
            Has("Storage.Save", "e.Save(11)", "exact: Storage (element)"),
            Has("Storage.Save", "e.Save(12)", "exact: Storage (element)"),
            Not("Storage.Save", "o.Save(13)", ""),
            Not("Storage.Save", "o.Save(2)", ""),
            Has("NewStorage", "NewStorage(5)", "exact: direct"),
            Has("writeAtomic", "writeAtomic(6)", "exact: direct"),
            Has("WriteAtomic", "storage.WriteAtomic(7)", "exact"),
            Has("Store.Close", "st.Close(16)", "exact: Store"),
            Def("main.go", "Service"),
            Def("main.go", "writeAtomic"),
        ],
    },
    Case {
        lang: "c",
        files: &[(
            "app.c",
            r#"typedef struct Storage { int n; } Storage;
Storage* storage_create(int n) { return 0; }
void storage_save(Storage* s, int n) {}
static void write_atomic(int n) {}
void run(Storage* s) {
    storage_save(s, 1);
    Storage* x = storage_create(5);
    write_atomic(6);
}
"#,
        )],
        checks: &[
            Has("storage_save", "storage_save(s, 1)", "exact: direct"),
            Has("storage_create", "storage_create(5)", "exact: direct"),
            Has("write_atomic", "write_atomic(6)", "exact: direct"),
            Def("app.c", "Storage"),
            Def("app.c", "write_atomic"),
        ],
    },
    Case {
        lang: "cpp",
        files: &[(
            "app.cpp",
            r#"class Storage {
public:
    static Storage* create(int n) { return new Storage(); }
    void save(int n) {}
};
class Other {
public:
    void save(int n) {}
};
namespace storage {
void write_atomic(int n) {}
}
void write_atomic(int n) {}
class Service {
    Storage* store;
    void go() { this->store->save(4); }
};
void run(Storage* s, Other* o, Other* storage) {
    s->save(1);
    o->save(2);
    Storage* x = Storage::create(5);
    x->save(3);
    auto y = new Storage();
    y->save(8);
    write_atomic(6);
    storage::write_atomic(7);
}
"#,
        )],
        checks: &[
            Has("Storage.save", "s->save(1)", "exact: Storage"),
            Has("Storage.save", "x->save(3)", "exact: Storage"),
            Has("Storage.save", "y->save(8)", "exact: Storage"),
            Has("Storage.save", "store->save(4)", "exact: Storage"),
            Not("Storage.save", "o->save(2)", ""),
            Has("Storage.create", "create(5)", "exact: Storage"),
            Has("write_atomic", "write_atomic(6)", "exact: direct"),
            Not("write_atomic", "storage::write_atomic(7)", "Other"),
            Has("write_atomic", "storage::write_atomic(7)", "exact"),
            Def("app.cpp", "Service"),
            Def("app.cpp", "write_atomic"),
        ],
    },
    Case {
        lang: "python",
        files: &[
            (
                "app.py",
                r#"import storage


class Storage:
    @staticmethod
    def create(n) -> "Storage":
        return Storage()

    def save(self, n):
        pass


class Other:
    def save(self, n):
        pass


def write_atomic(n):
    pass


class Service:
    def __init__(self, store: Storage):
        self.store = store
        self.cache = Storage()

    def go(self):
        self.store.save(4)

    def go2(self):
        self.cache.save(14)


def run(s: Storage, o: Other):
    s.save(1)
    o.save(2)
    x = Storage.create(5)
    x.save(3)
    y = Storage()
    y.save(8)
    write_atomic(6)
    storage.write_atomic(7)
"#,
            ),
            ("storage.py", "def write_atomic(n):\n    pass\n"),
        ],
        checks: &[
            Has("Storage.save", "s.save(1)", "exact: Storage"),
            Has("Storage.save", "x.save(3)", "exact: Storage"),
            Has("Storage.save", "y.save(8)", "exact: Storage"),
            Has("Storage.save", "store.save(4)", "exact: Storage"),
            Not("Storage.save", "o.save(2)", ""),
            Has("Storage.create", "create(5)", "exact: Storage"),
            Has("write_atomic", "write_atomic(6)", "exact: direct"),
            Has("write_atomic", "storage.write_atomic(7)", "exact"),
            Has("Storage.save", "cache.save(14)", "exact: Storage"),
            Def("app.py", "Service"),
            Def("app.py", "write_atomic"),
        ],
    },
    Case {
        lang: "ruby",
        files: &[(
            "app.rb",
            r#"class Storage
  def self.create(n)
    Storage.new
  end

  def save(n)
  end
end

class Other
  def save(n)
  end
end

module Util
  def self.write_atomic(n)
  end
end

class Service
  def initialize
    @store = Storage.new
  end

  def go
    @store.save(4)
  end
end

def run(o)
  o.save(2)
  x = Storage.new
  x.save(3)
  Storage.create(5)
  Util.write_atomic(6)
  Util::write_atomic(7)
end
"#,
        )],
        checks: &[
            Has("Storage.save", "x.save(3)", "exact: Storage"),
            Has("Storage.save", "@store.save(4)", "exact: Storage"),
            Not("Storage.save", "o.save(2)", ""),
            Has("Storage.create", "create(5)", "exact: Storage"),
            Has("Util.write_atomic", "Util.write_atomic(6)", "exact: Util"),
            Has("Util.write_atomic", "Util::write_atomic(7)", "exact: Util"),
            Def("app.rb", "Service"),
            Def("app.rb", "write_atomic"),
            Def("Util.write_atomic", "write_atomic"),
        ],
    },
    // `class Admin::PostsController` is the nested one, not a second `PostsController`.
    Case {
        lang: "ruby-compact-class-name",
        files: &[(
            "a.rb",
            "module Admin; end\nclass PostsController\n  def index(x = 1) = 1 # public\nend\nclass Admin::PostsController\n  def index(x = 1) = 2 # admin\nend\ndef main\n  Admin::PostsController.new.index(1) # r-admin\n  PostsController.new.index(2) # r-public\nend\n",
        )],
        checks: &[
            Def("Admin::PostsController.index", "a.rb:6"),
            Def("Admin::PostsController", "a.rb:5-7"),
            Has("Admin::PostsController.index", "# r-admin", "exact"),
            Not("Admin::PostsController.index", "# r-public", ""),
            Has("PostsController.index", "# r-public", "exact"),
        ],
    },
    // `extend M`, `class << self; include M` and a concern's `ClassMethods` give the class its
    // methods, not the instances; `def self.m` and `def m` are two methods.
    Case {
        lang: "ruby-class-and-instance-level",
        files: &[(
            "a.rb",
            "module Finders\n  def lookup(x = 1) = 1\nend\nclass Dog\n  extend Finders\n  def lookup(x = 1) = 2\n  def go = lookup(1) # r-instance\nend\nmodule Types\n  extend ActiveSupport::Concern\n  module ClassMethods\n    def types(x = 1) = [1]\n  end\n  class_methods do\n    def kinds(x = 1) = [2]\n  end\nend\nclass Agent\n  include Types\n  def self.make(x = 1) = new\n  def scan(x = 1) = self.class.make(3) # r-self-class\n  def run(x = 1) = 1\nend\ndef main\n  Dog.lookup(1) # r-class\n  Agent.types(1) # r-types\n  Agent.kinds(1) # r-kinds\n  Agent.make(1) # r-make\n  Agent.new.make(2) # r-wrong-make\n  Agent.run(2) # r-wrong-run\nend\n",
        )],
        checks: &[
            Has("Finders.lookup", "# r-class", "hierarchy"),
            Not("Finders.lookup", "# r-instance", ""),
            Has("Dog.lookup", "# r-instance", "exact"),
            Def("Agent.types", "def types"),
            Has("ClassMethods.types", "# r-types", "hierarchy"),
            Has("Agent.types", "# r-types", "exact"),
            Has("Types.kinds", "# r-kinds", "hierarchy"),
            Has("Agent.make", "# r-make", "exact"),
            Has("Agent.make", "# r-self-class", "exact"),
            Has("Agent.make", "# r-wrong-make", "probable"),
            Has("Agent.run", "# r-wrong-run", "probable"),
        ],
    },
    // A name alone is a call unless it was assigned before or is a parameter.
    Case {
        lang: "ruby-bare-calls",
        files: &[(
            "gate.rb",
            "class Gate\n  attr_reader :limit\n  def check\n  end\n  def statement\n    check # b-statement\n  end\n  def value\n    x = check # b-value\n    [limit, x] # b-reader\n  end\n  def condition(a = check) # b-default\n    return a if check # b-condition\n    check.to_s # b-receiver\n    \"#{check}\" # b-string\n  end\n  def shadowed\n    check = 5\n    check # n-assigned\n  end\n  def parameter(check)\n    check # n-parameter\n  end\n  def block(xs)\n    xs.each { |check| check } # n-block\n    xs.each { check } # b-block\n    a, check = xs\n    check # n-multiple\n  end\n  def pattern(x)\n    case x\n    in { check: }\n      check # n-pattern\n    end\n  end\n  def keyword\n    build(check:) # b-shorthand\n  end\nend\n",
        )],
        checks: &[
            Has("Gate.check", "# b-statement", "exact"),
            Has("Gate.check", "# b-value", "exact"),
            Has("Gate.check", "# b-default", "exact"),
            Has("Gate.check", "# b-condition", "exact"),
            Has("Gate.check", "# b-receiver", "exact"),
            Has("Gate.check", "# b-string", "exact"),
            Has("Gate.check", "# b-block", "exact"),
            Has("Gate.check", "# b-shorthand", "exact"),
            Has("check", "# b-statement", "exact"),
            Has("Gate.limit", "# b-reader", "exact"),
            Not("Gate.check", "# n-assigned", ""),
            Not("Gate.check", "# n-parameter", ""),
            Not("Gate.check", "# n-block", ""),
            Not("Gate.check", "# n-multiple", ""),
            Not("Gate.check", "# n-pattern", ""),
        ],
    },
    // Methods run by the name a symbol gives.
    Case {
        lang: "ruby-named-by-symbol",
        files: &[
            (
                "app.rb",
                "class ApplicationController\n  def require_login\n  end\nend\nclass PostsController < ApplicationController\n  before_action :require_login, only: [:show] # s-action\n  rescue_from ArgumentError, with: :oops # s-with\n  validates :title, if: %w[a], unless: [:draft?] # s-unless\n  def show\n  end\n  def oops\n  end\n  def draft?\n  end\nend\n",
            ),
            (
                "run.rake",
                "task old: :environment do\n  PostsController.new.send(:oops) # s-send\n  all.map(&:draft?) # s-block\nend\n",
            ),
        ],
        checks: &[
            Has(
                "ApplicationController.require_login",
                "# s-action",
                "probable: named by a symbol",
            ),
            Has("require_login", "# s-action", "probable: named by a symbol"),
            Has(
                "PostsController.oops",
                "# s-with",
                "probable: named by a symbol",
            ),
            Has(
                "PostsController.oops",
                "# s-send",
                "probable: named by a symbol",
            ),
            Has(
                "PostsController.draft?",
                "# s-unless",
                "probable: named by a symbol",
            ),
            Has("draft?", "# s-block", "probable: named by a symbol"),
            // `only:` names an action, not a method to run.
            Not("PostsController.show", "# s-action", ""),
        ],
    },
    // Constants, and the members `delegate` and `enum` define.
    Case {
        lang: "ruby-constants-and-macros",
        files: &[
            (
                "post.rb",
                "class Post < Base\n  MAX_AGE = 30\n  delegate :nickname, to: :author\n  delegate :email, to: :author, prefix: true\n  enum :state, {draft: 0, live: 1}\n  def old?\n    age > MAX_AGE # c-own\n  end\nend\n",
            ),
            (
                "use.rb",
                "class Use\n  def go(post)\n    a = Post::MAX_AGE # c-scoped\n    [a, post.nickname, post.draft?] # c-members\n  end\nend\nclass Rule < Post\n  def far = MAX_AGE # c-far\nend\n",
            ),
        ],
        checks: &[
            Def("Post.MAX_AGE", "MAX_AGE = 30"),
            Def("MAX_AGE", "MAX_AGE = 30"),
            Has("Post::MAX_AGE", "# c-own", "exact"),
            Has("Post::MAX_AGE", "# c-scoped", "exact"),
            Has("Post::MAX_AGE", "# c-far", "probable"),
            Has("MAX_AGE", "# c-far", "probable"),
            Def("Post.nickname", "delegate :nickname"),
            Def("Post.author_email", "delegate :email"),
            Def("Post.state", "enum :state"),
            Has("Post.draft?", "# c-members", "probable"),
        ],
    },
    Case {
        lang: "ruby-class-constants",
        files: &[(
            "shapes.rb",
            "class Base\n  def self.build = new\nend\nmodule Shapes\n  Pair = Struct.new(:l, :r) do\n    def total = l + r\n  end\n  Kid = Class.new(Base)\n  Alias = Base\nend\nclass Uses\n  def run\n    Shapes::Pair.new(1, 2).total # c-pair\n    Shapes::Kid.build # c-kid\n    Shapes::Alias.build # c-alias\n  end\nend\n",
        )],
        checks: &[
            Def("Pair", "type Pair"),
            Has("Pair", "# c-pair", "exact"),
            Def("Pair.total", "def total"),
            Has("Alias", "# c-alias", "exact"),
            Has("Base.build", "# c-kid", "hierarchy"),
            Has("Base.build", "# c-alias", "hierarchy"),
        ],
    },
    Case {
        lang: "php",
        files: &[(
            "app.php",
            r#"<?php
namespace App;

class Storage {
    public static function create(int $n): Storage { return new Storage(); }
    public function save(int $n): void {}
}
class Other {
    public function save(int $n): void {}
}
function write_atomic(int $n): void {}
function make_storage() { return new Storage(); }
class Service {
    private Storage $store;
    public function go(): void { $this->store->save(4); }
}
function run(Storage $s, Other $o): void {
    $s->save(1);
    $o->save(2);
    $x = Storage::create(5);
    $x->save(3);
    $y = new Storage();
    $y->save(8);
    write_atomic(6);
    \App\write_atomic(7);
    make_storage()->save(17);
    $z = make_storage();
    $z->save(18);
}
"#,
        )],
        checks: &[
            Has("Storage.save", "$s->save(1)", "exact: Storage"),
            Has("Storage.save", "$x->save(3)", "exact: Storage"),
            Has("Storage.save", "$y->save(8)", "exact: Storage"),
            Has("Storage.save", "store->save(4)", "exact: Storage"),
            Not("Storage.save", "$o->save(2)", ""),
            Has("Storage.create", "create(5)", "exact: Storage"),
            Has("write_atomic", "write_atomic(6)", "exact: direct"),
            Has("write_atomic", "\\App\\write_atomic(7)", "exact"),
            Has("Storage.save", "make_storage()->save(17)", "exact: Storage"),
            Has("Storage.save", "$z->save(18)", "exact: Storage"),
            Def("app.php", "Service"),
            Def("app.php", "write_atomic"),
        ],
    },
    Case {
        lang: "typescript",
        files: &[
            (
                "app.ts",
                r#"import * as storage from './storage';

export class Storage {
  static create(n: number): Storage { return new Storage(); }
  save(n: number): void {}
}
export class Other {
  save(n: number): void {}
}
export function writeAtomic(n: number): void {}
class Service {
  constructor(private store: Storage) {}
  go(): void { this.store.save(4); }
}
export function run(s: Storage, o: Other): void {
  s.save(1);
  o.save(2);
  const x = Storage.create(5);
  x.save(3);
  const y = new Storage();
  y.save(8);
  writeAtomic(6);
  storage.writeAtomic(7);
  (s as any).save(19);
}
describe('storage', () => {
  const p = new Storage();
  it('saves', () => {
    p.save(20);
  });
});
"#,
            ),
            (
                "storage.ts",
                "export function writeAtomic(n: number): void {}\n",
            ),
        ],
        checks: &[
            Has("Storage.save", "s.save(1)", "exact: Storage"),
            Has("Storage.save", "x.save(3)", "exact: Storage"),
            Has("Storage.save", "y.save(8)", "exact: Storage"),
            Has("Storage.save", "store.save(4)", "exact: Storage"),
            Not("Storage.save", "o.save(2)", ""),
            Has("Storage.create", "create(5)", "exact: Storage"),
            Has("writeAtomic", "writeAtomic(6)", "exact: direct"),
            Has("writeAtomic", "storage.writeAtomic(7)", "exact"),
            Has("Storage.save", "(s as any).save(19)", "exact: Storage"),
            Has("Storage.save", "p.save(20)", "exact: Storage"),
            InTests("Storage.save", "p.save(20)"),
            Def("app.ts", "Service"),
            Def("app.ts", "writeAtomic"),
        ],
    },
    Case {
        lang: "javascript",
        files: &[
            (
                "app.js",
                r#"import * as storage from './storage.js';

export class Storage {
  static create(n) { return new Storage(); }
  save(n) {}
}
export class Other {
  save(n) {}
}
export function writeAtomic(n) {}
class Service {
  constructor() { this.store = new Storage(); }
  go() { this.store.save(4); }
}
export function run(o) {
  o.save(2);
  const y = new Storage();
  y.save(8);
  writeAtomic(6);
  storage.writeAtomic(7);
  Storage.create(5);
}
"#,
            ),
            ("storage.js", "export function writeAtomic(n) {}\n"),
        ],
        checks: &[
            Has("Storage.save", "y.save(8)", "exact: Storage"),
            Has("Storage.save", "store.save(4)", "exact: Storage"),
            Not("Storage.save", "o.save(2)", ""),
            Has("Storage.create", "create(5)", "exact: Storage"),
            Has("writeAtomic", "writeAtomic(6)", "exact: direct"),
            Has("writeAtomic", "storage.writeAtomic(7)", "exact"),
            Def("app.js", "Service"),
            Def("app.js", "writeAtomic"),
        ],
    },
    Case {
        lang: "pascal",
        files: &[(
            "app.pas",
            r#"unit App;

interface

type
  TStorage = class
  public
    class function Make(n: Integer): TStorage;
    procedure Save(n: Integer);
  end;

  TOther = class
  public
    procedure Save(n: Integer);
  end;

procedure WriteAtomic(n: Integer);

implementation

class function TStorage.Make(n: Integer): TStorage;
begin
  Result := TStorage.Create;
end;

procedure TStorage.Save(n: Integer);
begin
end;

procedure TOther.Save(n: Integer);
begin
end;

procedure WriteAtomic(n: Integer);
begin
end;

procedure Run(s: TStorage; o: TOther);
var
  x: TStorage;
begin
  s.Save(1);
  o.Save(2);
  x := TStorage.Make(5);
  x.Save(3);
  WriteAtomic(6);
end;

end.
"#,
        )],
        checks: &[
            Has("TStorage.Save", "s.Save(1)", "exact: TStorage"),
            Has("TStorage.Save", "x.Save(3)", "exact: TStorage"),
            Not("TStorage.Save", "o.Save(2)", ""),
            Has("TStorage.Make", "Make(5)", "exact: TStorage"),
            Has("WriteAtomic", "WriteAtomic(6)", "exact: direct"),
            Def("app.pas", "TStorage"),
            Def("app.pas", "WriteAtomic"),
        ],
    },
    Case {
        lang: "swift",
        files: &[(
            "App.swift",
            r#"class Storage {
    static func create(_ n: Int) -> Storage { return Storage() }
    func save(_ n: Int) {}
}
class Other {
    func save(_ n: Int) {}
}
func writeAtomic(_ n: Int) {}
class Service {
    let store: Storage = Storage()
    func go() { self.store.save(4) }
}
func run(s: Storage, o: Other) {
    s.save(1)
    o.save(2)
    let x = Storage.create(5)
    x.save(3)
    let y = Storage()
    y.save(8)
    writeAtomic(6)
    let t = try Storage()
    t.save(15)
}
"#,
        )],
        checks: &[
            Has("Storage.save", "s.save(1)", "exact: Storage"),
            Has("Storage.save", "x.save(3)", "exact: Storage"),
            Has("Storage.save", "y.save(8)", "exact: Storage"),
            Has("Storage.save", "store.save(4)", "exact: Storage"),
            Has("Storage.save", "t.save(15)", "exact: Storage"),
            Not("Storage.save", "o.save(2)", ""),
            Has("Storage.create", "create(5)", "exact: Storage"),
            Has("writeAtomic", "writeAtomic(6)", "exact: direct"),
            Def("App.swift", "Service"),
            Def("App.swift", "writeAtomic"),
        ],
    },
    Case {
        lang: "dart",
        files: &[(
            "app.dart",
            r#"class Storage {
  static Storage create(int n) => Storage();
  void save(int n) {}
}
class Other {
  void save(int n) {}
}
void writeAtomic(int n) {}
class Service {
  final Storage store = Storage();
  void go() { this.store.save(4); }
}
void run(Storage s, Other o) {
  s.save(1);
  o.save(2);
  var x = Storage.create(5);
  x.save(3);
  var y = Storage();
  y.save(8);
  writeAtomic(6);
}
"#,
        )],
        checks: &[
            Has("Storage.save", "s.save(1)", "exact: Storage"),
            Has("Storage.save", "x.save(3)", "exact: Storage"),
            Has("Storage.save", "y.save(8)", "exact: Storage"),
            Has("Storage.save", "store.save(4)", "exact: Storage"),
            Not("Storage.save", "o.save(2)", ""),
            Has("Storage.create", "create(5)", "exact: Storage"),
            Has("writeAtomic", "writeAtomic(6)", "exact: direct"),
            Def("app.dart", "Service"),
            Def("app.dart", "writeAtomic"),
        ],
    },
    Case {
        lang: "lua",
        files: &[(
            "app.lua",
            r#"local Storage = {}
Storage.__index = Storage

function Storage.create(n)
  return setmetatable({}, Storage)
end

function Storage:save(n)
end

local Other = {}

function Other:save(n)
end

local function write_atomic(n)
end

local function run(o)
  o:save(2)
  local x = Storage.create(5)
  write_atomic(6)
end
"#,
        )],
        checks: &[
            Not("Storage.save", "o:save(2)", ""),
            Has("Storage.create", "create(5)", "exact: Storage"),
            Has("write_atomic", "write_atomic(6)", "exact: direct"),
            Def("app.lua", "save"),
            Def("app.lua", "write_atomic"),
        ],
    },
    Case {
        lang: "elixir",
        files: &[(
            "app.ex",
            r#"defmodule Storage do
  def create(n), do: %{n: n}
  def save(s, n), do: s
end

defmodule Other do
  def save(s, n), do: s
end

defmodule App do
  defp write_atomic(n), do: n

  def run(o) do
    s = Storage.create(5)
    Storage.save(s, 1)
    Other.save(o, 2)
    write_atomic(6)
  end
end
"#,
        )],
        checks: &[
            Has("Storage.save", "Storage.save(s, 1)", "exact: Storage"),
            Not("Storage.save", "Other.save(o, 2)", ""),
            Has("Storage.create", "create(5)", "exact: Storage"),
            Has("write_atomic", "write_atomic(6)", "exact: direct"),
            Def("app.ex", "save"),
            Def("app.ex", "write_atomic"),
        ],
    },
    Case {
        lang: "zig",
        files: &[(
            "app.zig",
            r#"const Storage = struct {
    n: i32,
    pub fn create(n: i32) Storage {
        return Storage{ .n = n };
    }
    pub fn save(self: *Storage, n: i32) void {
        _ = self;
        _ = n;
    }
};
const Other = struct {
    pub fn save(self: *Other, n: i32) void {
        _ = self;
        _ = n;
    }
};
fn writeAtomic(n: i32) void {
    _ = n;
}
const Service = struct {
    store: Storage,
    fn go(self: *Service) void {
        self.store.save(4);
    }
};
pub fn run(s: *Storage, o: *Other) void {
    s.save(1);
    o.save(2);
    var x = Storage.create(5);
    x.save(3);
    writeAtomic(6);
}
test "saves" {
    writeAtomic(9);
}
"#,
        )],
        checks: &[
            Has("Storage.save", "s.save(1)", "exact: Storage"),
            Has("Storage.save", "x.save(3)", "exact: Storage"),
            Has("Storage.save", "store.save(4)", "exact: Storage"),
            Not("Storage.save", "o.save(2)", ""),
            Has("Storage.create", "create(5)", "exact: Storage"),
            Has("writeAtomic", "writeAtomic(6)", "exact: direct"),
            InTests("writeAtomic", "writeAtomic(9)"),
            Def("app.zig", "Service"),
            Def("app.zig", "writeAtomic"),
        ],
    },
];

/// Inheritance and implicit `this`: `Base.save` must also list calls made through a subclass
/// (`s.save(12)`, `this.save(11)`) and bare `save(10)` calls inside the class hierarchy.
/// Gaps found by smoke tests on real projects: bare constructions, methods used as values,
/// Go interface methods and package-qualified types, module constants in outlines, and
/// queries by an import alias.
const GAPS: &[Case] = &[
    // A use no row speaks for is counted: values, getter reads, a property's accesses.
    Case {
        lang: "unclassified-lines",
        files: &[
            (
                "a.rs",
                "pub fn r_item(x: u32) -> u32 { x }\npub fn r_used(x: u32) -> u32 { x }\nfn r1() {\n    let f = r_item as fn(u32) -> u32;\n    f(r_used(1));\n    dbg!(r_item);\n}\n",
            ),
            (
                "a.dart",
                "enum DKind {\n  phone;\n  String get dicon => name;\n}\nString d1(DKind k) => k.dicon;\nString d2() => DKind.phone.dicon;\n",
            ),
            (
                "A.vb",
                "Public Class Movie\n    Public Property VTitle As String\n    Public Sub V1()\n        vtitle = \"a\"\n    End Sub\n    Public Sub V2()\n        Dim vtitle As String\n    End Sub\nEnd Class\n",
            ),
        ],
        checks: &[
            Out(
                "r_item",
                "> Note: 2 more line(s) in 1 file(s) mention `r_item`",
            ),
            NoOut("r_used", "unclassified"),
            Has("DKind.dicon", "String d1", "exact"),
            Has("DKind.dicon", "String d2", "exact"),
            Out(
                "Movie.VTitle",
                "> Note: 1 more line(s) in 1 file(s) mention `VTitle`",
            ),
            Has("Movie.VTitle", "vtitle = \"a\"", "exact"),
        ],
    },
    // A template haluz does not parse is not passed over: the note names it. Prose is no use.
    Case {
        lang: "mentions-in-files-not-parsed",
        files: &[
            (
                "user.rb",
                "class User\n  def full_name; end\n  def nick; end\n  def bio; end\nend\n",
            ),
            ("views/show.html.erb", "<p>\n<%= @user.full_name %>\n</p>\n"),
            (
                "views/list.haml",
                "%p= @user.full_name\n%b= @user.nickname\n",
            ),
            ("NOTES.txt", "bio is shown\n"),
            ("LICENSE", "bio\n"),
            ("server.key", "bio\n"),
        ],
        checks: &[
            Out(
                "full_name",
                "> Note: 2 line(s) in 2 file(s) haluz does not parse mention `full_name`: views/list.haml:1, views/show.html.erb:2\n",
            ),
            Out("User.full_name", "views/show.html.erb:2"),
            NoOut("nick", "does not parse"),
            NoOut("bio", "does not parse"),
        ],
    },
    // `x!!` has the type of `x`.
    Case {
        lang: "kotlin-not-null-assertion",
        files: &[(
            "a.kt",
            "class R { fun f() {} }\nclass A(val r: R?) {\n    fun go(p: R?) {\n        p!!.f()\n        r!!.f()\n        (p!!).f()\n        take(p!!)\n    }\n}\nfun take(r: R) {}\n",
        )],
        checks: &[
            Out("R.f", "- a.kt:4 in"),
            NoOut("R.f", "[probable"),
            Out("R.f", "- a.kt:5 in"),
            Out("R.f", "- a.kt:6 in"),
        ],
    },
    Case {
        lang: "java-enum-body-members",
        files: &[(
            "S.java",
            "enum S {\n    A, B;\n    private final String label = \"\";\n    static int MAX = 3;\n    String text() { return label; }\n}\n",
        )],
        checks: &[
            Out("S.label", "- S.java:3"),
            Out("S.label", "- S.java:5 in"),
            NoOut("S.label", "[probable"),
            Out("S.java", "fields: label:3, MAX:4"),
        ],
    },
    // Every name of `R a, *b;` is a field.
    Case {
        lang: "cpp-field-declarators",
        files: &[(
            "a.cpp",
            "struct R { void f(); };\nstruct A {\n  R a, *b;\n  R c, d;\n  void go() {\n    b->f();\n    d.f();\n  }\n};\n",
        )],
        checks: &[
            Out("R.f", "- a.cpp:6 in"),
            NoOut("R.f", "[probable"),
            Out("R.f", "- a.cpp:7 in"),
            Out("a.cpp", "fields: a:3, b:3, c:4, d:4"),
        ],
    },
    Case {
        lang: "vb-names-of-one-as",
        files: &[(
            "A.vb",
            "Class R\n  Public Sub F()\n  End Sub\nEnd Class\nClass A\n  Private a, b As R\n  Sub Go()\n    a.F()\n    b.F()\n  End Sub\nEnd Class\nModule G\n  Public x, y As R\nEnd Module\n",
        )],
        checks: &[
            Out("R.F", "- A.vb:8 in"),
            NoOut("R.F", "[probable"),
            Out("R.F", "- A.vb:9 in"),
            Out("G.x", "- A.vb:13"),
            Out("G.y", "- A.vb:13"),
        ],
    },
    Case {
        lang: "pascal-names-of-one-field",
        files: &[(
            "a.pas",
            "unit a;\ninterface\ntype\n  TR = class\n    procedure F;\n  end;\n  TA = class\n    FA, FB: TR;\n    procedure Go;\n  end;\nimplementation\nprocedure TR.F;\nbegin\nend;\nprocedure TA.Go;\nbegin\n  FA.F;\n  FB.F;\nend;\nend.\n",
        )],
        checks: &[
            Out("a.pas", "fields: FA:8, FB:8"),
            Out("TR.F", "- a.pas:17 in"),
            NoOut("TR.F", "[probable"),
            Out("TR.F", "- a.pas:18 in"),
        ],
    },
    Case {
        lang: "dart-members-and-extension-types",
        files: &[(
            "a.dart",
            "class A {\n  @override\n  final int id = 1;\n  var total = 0;\n  int get size => total;\n  void m() {}\n}\nextension type Id(int raw) {\n  int twice() => raw * 2;\n}\nvoid f(A a, Id i) {\n  print(a.size);\n  i.twice();\n}\n",
        )],
        checks: &[
            Out("a.dart", "fields: id:3, total:4"),
            Out("A.size", "- a.dart:12 in"),
            NoOut("A.size", "[probable"),
            Out("Id", "- a.dart:8"),
            Out("Id.twice", "- a.dart:13 in"),
            NoOut("Id.twice", "[probable"),
        ],
    },
    // A library's variables, seen through imports, exports with combinators, prefixes and parts.
    Case {
        lang: "dart-top-level-variables",
        files: &[
            ("pubspec.yaml", "name: acme\n"),
            (
                "lib/conf.dart",
                "part 'part.dart';\nint counter = 0;\nconst kMax = 3, kMin = 1;\nfinal A shared = A();\nint get level => 2;\nclass A {\n  int kMin = 0;\n  void m() {\n    print(kMax);\n    print(kMin);\n    counter = 1;\n  }\n}\n",
            ),
            (
                "lib/part.dart",
                "part of 'conf.dart';\nvoid inPart() {\n  print(kMax);\n}\n",
            ),
            ("lib/all.dart", "export 'conf.dart' hide counter;\n"),
            (
                "lib/use.dart",
                "import 'all.dart';\nimport 'package:acme/conf.dart' as c;\nvoid f(int level) {\n  print('$kMax');\n  print(counter);\n  c.counter++;\n  shared.m();\n  print(level);\n}\nvoid g() {\n  final kMax = 2;\n  print(kMax);\n  print(level);\n  foo(kMin: 1);\n}\n",
            ),
            (
                "lib/other.dart",
                "import 'package:other/conf.dart';\nvoid h() {\n  print(kMax);\n}\n",
            ),
        ],
        checks: &[
            Out("counter", "- lib/conf.dart:2"),
            Out("kMin", "- lib/conf.dart:3"),
            Out("kMax", "- lib/conf.dart:9 in"),
            NoOut("kMax", "[probable"),
            Out("kMax", "- lib/part.dart:3 in"),
            Out("kMax", "- lib/use.dart:4 in"),
            NoOut("kMax", "- lib/use.dart:12 in"),
            NoOut("kMax", "- lib/other.dart:3 in"),
            NoOut("kMin", "- lib/conf.dart:10 in"),
            NoOut("kMin", "- lib/use.dart:14 in"),
            Out("counter", "write (same file)"),
            Out("counter", "- lib/use.dart:6 in"),
            NoOut("counter", "[probable"),
            NoOut("counter", "- lib/use.dart:5 in"),
            Out("shared", "- lib/use.dart:7 in"),
            NoOut("shared", "[probable"),
            Out("level", "- lib/use.dart:13 in"),
            NoOut("level", "[probable"),
            NoOut("level", "- lib/use.dart:8 in"),
        ],
    },
    // A default-exported object literal is a type named after its file.
    Case {
        lang: "vue-options-api",
        files: &[
            (
                "Counter.vue",
                "<template><button @click=\"increment\">{{ count }}</button></template>\n<script>\nimport api from './api'\nexport default {\n  props: ['step'],\n  data() { return { count: 0 } },\n  computed: {\n    double() { return this.count * 2 },\n  },\n  methods: {\n    increment() {\n      this.log()\n      api.ping()\n    },\n    log() { return this.double },\n  },\n  mounted() { this.increment() },\n}\n</script>\n",
            ),
            (
                "Def.vue",
                "<script lang=\"ts\">\nexport default defineComponent({\n  methods: {\n    load() { this.reset() },\n    reset() {},\n  },\n})\n</script>\n",
            ),
            (
                "api.js",
                "export default {\n  ping() { return this.pong(); },\n  pong: () => 1,\n};\n",
            ),
            ("App.vue", "<template><Counter/></template>\n"),
        ],
        checks: &[
            Out("Counter.increment", "- Counter.vue:11"),
            Out("Counter.increment", "- Counter.vue:17 in"),
            NoOut("Counter.increment", "[probable"),
            Out("Counter.log", "- Counter.vue:12 in"),
            NoOut("Counter.log", "[probable"),
            Out("Counter.count", "- Counter.vue:6"),
            Out("Counter.count", "- Counter.vue:8 in"),
            NoOut("Counter.count", "[probable"),
            Out("Counter.double", "- Counter.vue:15 in"),
            NoOut("Counter.double", "[probable"),
            Out("Counter.step", "- Counter.vue:5"),
            Out("Def.reset", "- Def.vue:4 in"),
            NoOut("Def.reset", "[probable"),
            Out("api.ping", "- Counter.vue:13 in"),
            NoOut("api.ping", "[probable"),
            Out("api.pong", "- api.js:2 in"),
            NoOut("api.pong", "[probable"),
            Out("Counter", "- App.vue:1 in"),
            NoOut("Counter", "[probable"),
            Out("Counter", "1 def(s)"),
        ],
    },
    // Inner components and filters have another `this`; a name declared after the export is taken.
    Case {
        lang: "vue-options-review",
        files: &[
            (
                "N.vue",
                "<template><p @click=\"hit\">{{ total }}</p>\n<slot :hit=\"hit\"/></template>\n<script>\nexport default {\n  components: { inner: { methods: {\n    deep() { this.hit() } } } },\n  filters: {\n    up(v) { return this.hit() } },\n  emits: { save: (x) => true },\n  data() { return { total: 0 } },\n  methods: {\n    hit() {},\n    cb() { this.hit() },\n  },\n}\n</script>\n",
            ),
            (
                "P.vue",
                "<template><N ref=\"f\" v-slot=\"{ hit }\">\n<b @click=\"hit\">x</b></N></template>\n<script>\nexport default {\n  methods: { go() { this.$refs.f.hit() } },\n}\n</script>\n",
            ),
            (
                "late.js",
                "export default { late, go() { return late() } };\nfunction late() {}\n",
            ),
            ("use.js", "import x from './late';\nx.go();\n"),
        ],
        checks: &[
            Out("N.hit", "- N.vue:13 in"),
            Out("N.hit", "- N.vue:1 in"),
            NoOut("N.hit", "- N.vue:6 in"),
            NoOut("N.hit", "- N.vue:8 in"),
            Out("N.hit", "- P.vue:5"),
            Out("hit", "[probable: slot prop]"),
            Out("save", "1 def(s)"),
            Out("N.total", "- N.vue:1 in"),
            Out("go", "- use.js:2 in"),
            Out("late", "1 def(s)"),
        ],
    },
    Case {
        lang: "dart-setter-alone",
        files: &[("a.dart", "set only(int v) {}\nvoid f() {\n  only = 3;\n}\n")],
        checks: &[Out("only", "- a.dart:3 in"), NoOut("only", "[probable")],
    },
    // A file's outline lists the fields of its types, whatever the language.
    Case {
        lang: "outline-fields-java",
        files: &[(
            "A.java",
            "class A {\n    private int count, total;\n    @Inject\n    private String name;\n    void go() {}\n}\nrecord P(int x) {}\n",
        )],
        checks: &[
            Out("A.java", "fields: count:2, total:2, name:4"),
            NoOut("A.java", "x:"),
        ],
    },
    Case {
        lang: "outline-fields-typescript",
        files: &[(
            "a.ts",
            "export class A {\n  private count = 0;\n  constructor(private svc: Svc, plain: string) {}\n  go(): void {}\n}\nexport interface Opts { url: string; retry?: number }\nexport enum Color { Red }\n",
        )],
        checks: &[
            Out("a.ts", "fields: count:2, svc:3"),
            Out("a.ts", "fields: url:6, retry:6"),
            NoOut("a.ts", "plain"),
            NoOut("a.ts", "Red"),
        ],
    },
    Case {
        lang: "outline-fields-angular",
        files: &[(
            "a.component.ts",
            "@Component({selector: 'app-a', template: ''})\nexport class AComponent {\n  @Input() title: string;\n  private svc = inject(Svc);\n}\n",
        )],
        checks: &[Out("a.component.ts", "fields: title:3, svc:4")],
    },
    Case {
        lang: "outline-fields-javascript",
        files: &[(
            "a.js",
            "class A {\n  static max = 3;\n  constructor() {\n    this.name = '';\n  }\n}\n",
        )],
        checks: &[Out("a.js", "fields: max:2, name:4")],
    },
    Case {
        lang: "outline-fields-svelte",
        files: &[(
            "a.svelte",
            "<script lang=\"ts\">\nclass V {\n  count = 0;\n}\n</script>\n",
        )],
        checks: &[Out("a.svelte", "fields: count:3")],
    },
    Case {
        lang: "outline-fields-vue",
        files: &[("a.vue", "<script>\nclass V {\n  count = 0;\n}\n</script>\n")],
        checks: &[Out("a.vue", "fields: count:3")],
    },
    Case {
        lang: "outline-fields-php",
        files: &[(
            "A.php",
            "<?php\nclass A {\n    const MAX = 3;\n    protected ?string $name;\n    public function __construct(private Svc $svc) {}\n}\n",
        )],
        checks: &[Out("A.php", "fields: MAX:3, name:4, svc:5")],
    },
    Case {
        lang: "outline-fields-python",
        files: &[(
            "a.py",
            "class A:\n    MAX = 3\n    def __init__(self, svc):\n        self.svc = svc\n",
        )],
        checks: &[Out("a.py", "fields: MAX:2, svc:4")],
    },
    Case {
        lang: "outline-fields-go",
        files: &[(
            "a.go",
            "package a\n\ntype A struct {\n\tCount int\n\tName, Other string\n}\n",
        )],
        checks: &[Out("a.go", "fields: Count:4, Name:5, Other:5")],
    },
    Case {
        lang: "outline-fields-rust",
        files: &[(
            "a.rs",
            "pub struct A {\n    pub count: u32,\n    name: String,\n}\npub enum E { X(u8) }\n",
        )],
        checks: &[Out("a.rs", "fields: count:2, name:3"), NoOut("a.rs", "X:")],
    },
    Case {
        lang: "outline-fields-c",
        files: &[("a.c", "struct S { int a; char *b; };\n")],
        checks: &[Out("a.c", "fields: a:1, b:1")],
    },
    Case {
        lang: "outline-fields-cpp",
        files: &[(
            "a.cpp",
            "class A {\npublic:\n  std::string name;\n  int other;\n  void go();\n};\n",
        )],
        checks: &[Out("a.cpp", "fields: name:3, other:4")],
    },
    Case {
        lang: "outline-fields-dart",
        files: &[(
            "a.dart",
            "class A {\n  int count = 0;\n  final String name;\n  void go() {}\n}\n",
        )],
        checks: &[Out("a.dart", "fields: count:2, name:3")],
    },
    Case {
        lang: "outline-fields-scala",
        files: &[(
            "A.scala",
            "class A(val svc: Svc, plain: Int) {\n  def go(): Unit = {}\n}\ncase class D(a: Int)\n",
        )],
        checks: &[
            Out("A.scala", "fields: svc:1"),
            Out("A.scala", "fields: a:4"),
            NoOut("A.scala", "plain"),
        ],
    },
    Case {
        lang: "outline-fields-vb",
        files: &[(
            "A.vb",
            "Public Class A\n    Private count As Integer\nEnd Class\n",
        )],
        checks: &[Out("A.vb", "fields: count:2")],
    },
    Case {
        lang: "outline-fields-proto",
        files: &[("a.proto", "message M {\n  string name = 1;\n}\n")],
        checks: &[Out("a.proto", "fields: name:2")],
    },
    Case {
        lang: "outline-fields-sql",
        files: &[(
            "a.sql",
            "CREATE TABLE users (\n  id INT,\n  name TEXT\n);\n",
        )],
        checks: &[Out("a.sql", "fields: id:2, name:3")],
    },
    Case {
        lang: "outline-fields-kotlin",
        files: &[(
            "A.kt",
            "class A(private val svc: Svc, plain: Int) {\n    val count = 0\n}\n",
        )],
        checks: &[
            Out("A.kt", "- 1 `private val svc: Svc`"),
            Out("A.kt", "- 2 `val count = 0`"),
            NoOut("A.kt", "plain"),
        ],
    },
    Case {
        lang: "outline-fields-decorated-ts",
        files: &[(
            "a.ts",
            "export class A {\n  @Column({\n    name: \"title\",\n  })\n  title: string;\n  @Input()\n  ref: Ref;\n  constructor(\n    @Inject(TOKEN)\n    private readonly svc: Svc,\n  ) {}\n}\n",
        )],
        checks: &[Out("a.ts", "fields: title:5, ref:7, svc:10")],
    },
    Case {
        lang: "outline-fields-decorated-php",
        files: &[(
            "A.php",
            "<?php\nclass A {\n    public function __construct(\n        #[Autowire]\n        private Svc $svc,\n    ) {}\n}\nenum E: string {\n    case ONE = 'a';\n    const LAST = 1;\n}\n",
        )],
        checks: &[
            Out("A.php", "fields: svc:5"),
            Out("A.php", "fields: LAST:10"),
            NoOut("A.php", "ONE"),
        ],
    },
    Case {
        lang: "outline-fields-lombok",
        files: &[(
            "User.java",
            "import lombok.Data;\n@Data\npublic class User {\n    private String name;\n}\n",
        )],
        checks: &[
            Out("User.java", "fields: name:4\n"),
            Out("User.java", "method getName"),
        ],
    },
    Case {
        lang: "outline-fields-java-record",
        files: &[(
            "R.java",
            "@JsonPropertyOrder({\"x\"})\npublic record R(int x) {}\n",
        )],
        checks: &[Out("R.java", "- 1-2 `type R`"), NoOut("R.java", "fields:")],
    },
    Case {
        lang: "outline-fields-kotlin-parameters",
        files: &[("A.kt", "class A(cb: () -> Unit = {}, plain: Int)\n")],
        checks: &[Out("A.kt", "`type A`"), NoOut("A.kt", "plain")],
    },
    Case {
        lang: "outline-fields-scala-parameters",
        files: &[(
            "A.scala",
            "class A(cb: () => Unit = { () => }, plain: Int)\ncase class D(a: Int)(hidden: Int)\n",
        )],
        checks: &[
            Out("A.scala", "fields: a:2"),
            NoOut("A.scala", "plain"),
            NoOut("A.scala", "hidden"),
        ],
    },
    Case {
        lang: "outline-fields-python-self",
        files: &[(
            "a.py",
            "class A:\n    name: str\n    count = 0\n    def __init__(self, name):\n        self.name = name\n        self.count = 1\n        self.late = 2\n",
        )],
        checks: &[Out("a.py", "fields: name:2, count:3, late:7\n")],
    },
    Case {
        lang: "outline-fields-commented-ts",
        files: &[(
            "a.ts",
            "class A {\n  @Input()\n  // don't rename title\n  title: string;\n  @ViewChild(\"x\")\n  /* the el's ref */\n  el: ElementRef;\n}\n",
        )],
        checks: &[Out("a.ts", "fields: title:4, el:7\n")],
    },
    Case {
        lang: "outline-fields-scala-lists",
        files: &[(
            "A.scala",
            "enum Planet(val mass: Double, r: Double) {\n  case Earth extends Planet(1, 2)\n}\ncase class C(close: String = \")\", n: Int)\ncase class  G[T <: (Int, Int)](h: T)(hidden: Int)\n",
        )],
        checks: &[
            Out("A.scala", "fields: mass:1\n"),
            Out("A.scala", "fields: close:4, n:4\n"),
            Out("A.scala", "fields: h:5\n"),
        ],
    },
    Case {
        lang: "outline-fields-beside-method",
        files: &[(
            "B.java",
            "class B { private int size; int size() { return size; } }\n",
        )],
        checks: &[Out("B.java", "fields: size:1\n")],
    },
    // Names a list does not find are answered as they are alone: the only similar name, the note.
    Case {
        lang: "missing-names-of-a-list",
        files: &[(
            "a.rs",
            "pub struct ClickUpClient;\npub fn found_one() {}\nfn u() {\n    found_one();\n}\n",
        )],
        checks: &[
            Out("found_one ClickUp nosuchaa", "type ClickUpClient"),
            Out(
                "found_one ClickUp nosuchaa",
                "> Note: not found: `nosuchaa`",
            ),
            Out(
                "nosuchaa nosuchbb",
                "> Note: not found: `nosuchaa`, `nosuchbb`",
            ),
        ],
    },
    // `!` before a call or a field read is the whole expression's: the receiver stays the same.
    Case {
        lang: "negated-call-and-field",
        files: &[
            (
                "a.kt",
                "class KBox {\n    var kflag = false\n    fun khit() = true\n    fun own() = !khit() // k-own\n}\nclass KHold(val box: KBox) { fun h() = !box.khit() } // k-field\nfun kfree() = true\nfun k0(): KBox = KBox()\nfun k1(x: KBox) = !x.khit() // k-call\nfun k2(b: Boolean) = b && !!kfree() // k-free\nfun k3() = !k0().khit() // k-chain\nfun k4(x: KHold) = !x.box.khit() // k-deep\nfun k5(x: KBox) = !x.kflag // k-read\nfun k6(x: KBox) = !(x.khit()) // k-paren\n",
            ),
            (
                "a.swift",
                "class SBox {\n    var sflag = false\n    func shot() -> Bool { return true }\n    func own() -> Bool { return !shot() } // s-own\n}\nfunc sfree() -> Bool { return true }\nfunc s1(x: SBox) -> Bool { return !x.shot() } // s-call\nfunc s2() -> Bool { return !sfree() } // s-free\nfunc s3(x: SBox) -> Bool { return !x.sflag } // s-read\n",
            ),
            (
                "a.rs",
                "pub struct RBox { rflag: bool }\nimpl RBox {\n    fn rhit(&self) -> bool { true }\n    fn own(&self) -> bool { !self.rflag } // r-own\n}\nfn r1(x: &RBox) -> bool { !x.rflag } // r-read\nfn r2(x: &RBox) -> bool { !x.rhit() } // r-call\nfn r3(x: &RBox) -> Vec<bool> { vec![x.rflag] } // r-macro\n",
            ),
            (
                "A.java",
                "class JBox {\n    boolean jflag;\n    boolean jhit() { return true; }\n    boolean own() { return !jhit(); } // j-own\n    boolean j1(JBox x) { return !x.jflag; } // j-read\n    boolean j2(JBox x) { return !x.jhit(); } // j-call\n}\n",
            ),
            (
                "A.cs",
                "class CBox {\n    public bool Cflag;\n    bool Chit() { return true; }\n    bool Own() { return !Chit(); } // c-own\n    bool C1(CBox x) { return !x.Cflag; } // c-read\n    bool C2(CBox x) { return !x.Chit(); } // c-call\n}\n",
            ),
            (
                "a.ts",
                "export class TBox { tflag = false; thit() { return true; } }\nexport const t1 = (x: TBox) => !x.tflag; // t-read\nexport const t2 = (x: TBox) => !x.thit(); // t-call\n",
            ),
            (
                "a.dart",
                "class DBox { bool dflag = false; bool dhit() => true; }\nbool d1(DBox x) => !x.dflag; // d-read\nbool d2(DBox x) => !x.dhit(); // d-call\n",
            ),
            (
                "a.go",
                "package a\n\ntype GBox struct{ gflag bool }\n\nfunc (b *GBox) ghit() bool { return true }\nfunc g1(x *GBox) bool { return !x.gflag } // g-read\nfunc g2(x *GBox) bool { return !x.ghit() } // g-call\n",
            ),
            (
                "a.cpp",
                "struct PBox { bool pflag; bool phit() { return true; } };\nbool p1(PBox* x) { return !x->pflag; } // p-read\nbool p2(PBox* x) { return !x->phit(); } // p-call\n",
            ),
            (
                "a.scala",
                "class LBox { val lflag = false; def lhit(): Boolean = true }\nobject L {\n  def l1(x: LBox): Boolean = !x.lflag // l-read\n  def l2(x: LBox): Boolean = !x.lhit() // l-call\n}\n",
            ),
            (
                "a.py",
                "class YBox:\n    def __init__(self):\n        self.yflag = False\n    def yhit(self): return True\ndef y1(x: YBox): return not x.yflag  # y-read\ndef y2(x: YBox): return not x.yhit()  # y-call\n",
            ),
        ],
        checks: &[
            Has("KBox.khit", "// k-own", "exact"),
            Has("KBox.khit", "// k-field", "exact"),
            Has("KBox.khit", "// k-call", "exact"),
            Has("KBox.khit", "// k-chain", "exact"),
            Has("KBox.khit", "// k-deep", "exact"),
            Has("KBox.khit", "// k-paren", "exact"),
            Has("kfree", "// k-free", "exact"),
            Has("KBox.kflag", "// k-read", "exact"),
            Has("SBox.shot", "// s-own", "exact"),
            Has("SBox.shot", "// s-call", "exact"),
            Has("sfree", "// s-free", "exact"),
            Has("SBox.sflag", "// s-read", "exact"),
            Has("RBox.rflag", "// r-own", "exact"),
            Has("RBox.rflag", "// r-read", "exact"),
            Has("RBox.rflag", "// r-macro", "exact"),
            Has("RBox.rhit", "// r-call", "exact"),
            Has("JBox.jhit", "// j-own", "exact"),
            Has("JBox.jflag", "// j-read", "exact"),
            Has("JBox.jhit", "// j-call", "exact"),
            Has("CBox.Chit", "// c-own", "exact"),
            Has("CBox.Cflag", "// c-read", "exact"),
            Has("CBox.Chit", "// c-call", "exact"),
            Has("TBox.tflag", "// t-read", "exact"),
            Has("TBox.thit", "// t-call", "exact"),
            Has("DBox.dflag", "// d-read", "exact"),
            Has("DBox.dhit", "// d-call", "exact"),
            Has("GBox.gflag", "// g-read", "exact"),
            Has("GBox.ghit", "// g-call", "exact"),
            Has("PBox.pflag", "// p-read", "exact"),
            Has("PBox.phit", "// p-call", "exact"),
            Has("LBox.lflag", "// l-read", "exact"),
            Has("LBox.lhit", "// l-call", "exact"),
            Has("YBox.yflag", "# y-read", "exact"),
            Has("YBox.yhit", "# y-call", "exact"),
        ],
    },
    // A field read or written on a receiver of unknown type is listed weak, as a call is; another
    // type's field stays out.
    Case {
        lang: "rust-field-unknown-receiver",
        files: &[(
            "src/lib.rs",
            "pub struct Bind { pub scope_end: usize }\npub struct Other { pub width: usize }\nfn a(b: &Bind, o: &Other) -> usize {\n    b.scope_end; // typed\n    o.scope_end; // other\n    ext::load().iter().find(|x| x.scope_end > 1); // closure\n    ext::with(|x| x.scope_end = 2); // write\n    (*ext::get()).scope_end; // unparsed\n    // x.scope_end in a comment\n    let r = 0..scope_end; // range\n    let t = ext::load(); t.scope_end + b.scope_end // both\n}\n",
        )],
        checks: &[
            Has("scope_end", "// typed", "exact: access: Bind (param)"),
            Has("scope_end", "// closure", "unresolved receiver"),
            Has("scope_end", "// write", "unresolved receiver"),
            Has("scope_end", "// unparsed", "unresolved receiver"),
            Has("scope_end", "// both", "exact"),
            Not("scope_end", "// both", "unresolved"),
            Not("scope_end", "// other", ""),
            Not("scope_end", "in a comment", ""),
            Not("scope_end", "// range", ""),
            Has("Bind.scope_end", "// typed", "exact: access: Bind (param)"),
            Has(
                "Bind.scope_end",
                "// closure",
                "probable: receiver of unknown type",
            ),
            Has(
                "Bind.scope_end",
                "// write",
                "probable: receiver of unknown type",
            ),
            Has(
                "Bind.scope_end",
                "// unparsed",
                "probable: receiver of unknown type",
            ),
            Not("Bind.scope_end", "// other", ""),
        ],
    },
    Case {
        lang: "ts-field-unknown-receiver",
        files: &[(
            "a.ts",
            "import * as cfg from 'cfg';\nexport class Box { maxSize = 1; }\nexport class Other { maxLen = 1; }\nexport function f(b: Box, o: Other, u, xs: any[], t: cfg.maxSize /* type */) {\n  b.maxSize; // typed\n  o.maxSize; // other\n  u.maxSize = 2; // write\n  xs.map(x => x.maxSize); // closure\n  (u as any).maxSize; // cast\n  const s = 'u.maxSize'; // string\n  const c = [...maxSize]; // spread\n}\n",
        )],
        checks: &[
            Has("maxSize", "// typed", "exact: access: Box (param)"),
            Has("maxSize", "// write", "unresolved receiver"),
            Has("maxSize", "// closure", "unresolved receiver"),
            Has("maxSize", "// cast", "unresolved receiver"),
            Not("maxSize", "// other", ""),
            Not("maxSize", "// string", ""),
            Not("maxSize", "// spread", ""),
            Not("maxSize", "/* type */", "unresolved"),
            // No other type has the name: rows, under a weak label.
            Has(
                "Box.maxSize",
                "// write",
                "probable: receiver of unknown type",
            ),
            Has(
                "Box.maxSize",
                "// closure",
                "probable: receiver of unknown type",
            ),
            Has(
                "Box.maxSize",
                "// cast",
                "probable: receiver of unknown type",
            ),
            Not("Box.maxSize", "// other", ""),
        ],
    },
    // No syntax tree to tell a comment or a string from code: the line does.
    Case {
        lang: "vb-field-unknown-receiver",
        files: &[(
            "a.vb",
            "Class Box\n  Public MaxSize As Integer\n  Sub F(b As Box, u)\n    Dim a = b.MaxSize\n    Dim c = \"x\" & u.MaxSize\n    ' see u.MaxSize\n    Dim d = \"u.MaxSize\"\n  End Sub\nEnd Class\n",
        )],
        checks: &[
            Has("MaxSize", "Dim a =", "exact"),
            Has("MaxSize", "Dim c =", "unresolved receiver"),
            Not("MaxSize", "' see", ""),
            Not("MaxSize", "Dim d =", ""),
        ],
    },
    // `x = require('pkg')` is not the repository's `format`; a relative module still is.
    Case {
        lang: "js-package-receiver",
        files: &[
            (
                "lib/mine.js",
                "function format(x) { return x; }\nexports.format = format;\n",
            ),
            (
                "use.js",
                "var ct = require('content-type');\nimport pkg from 'some-pkg';\nvar mine = require('./lib/mine');\nfunction a(x) {\n  ct.format(x); // p-require\n  pkg.format(x); // p-import\n  mine.format(x); // p-local\n}\n",
            ),
        ],
        checks: &[
            Has("format", "// p-require", "probable"),
            Has("format", "// p-import", "probable"),
            Has("format", "// p-local", "exact"),
        ],
    },
    // A bare specifier can name the repository's own module: a tsconfig alias, a bundler's
    // `~/`, a `baseUrl` path, a workspace package by plain version. A declared dependency, a
    // package of a similar name and a single imported value stay guesses.
    Case {
        lang: "ts-aliased-module-receiver",
        files: &[
            (
                "tsconfig.json",
                "{\"compilerOptions\": {\"paths\": {\"*\": [\"types/*\"], \"@lib/*\": [\"src/util/*\"], \"re\": [\"src/re\"]}}}",
            ),
            (
                "package.json",
                "{\"author\": {\"name\": \"x\"}, \"name\": \"root\", \"dependencies\": {\"util\": \"1\", \"re-dom\": \"1\"}}",
            ),
            (
                "packages/core/package.json",
                "{\"author\": {\"name\": \"x\"}, \"name\": \"@acme/core\"}",
            ),
            (
                "packages/web/package.json",
                "{\"name\": \"@acme/web\", \"dependencies\": {\"@acme/core\": \"^1.0.0\"}}",
            ),
            (
                "packages/core/src/index.ts",
                "export function weigh(a: string) { return a; }\n",
            ),
            (
                "packages/web/src/main.ts",
                "import * as core from '@acme/core';\nimport { client } from '@acme/core';\nexport const w = core.weigh('a'); // am-package\nexport const v = client.weigh('a'); // am-value\n",
            ),
            (
                "src/util/text.ts",
                "export function shape(a: string) { return a; }\n",
            ),
            (
                "src/app/a.ts",
                "import * as lib from '@lib/text';\nimport * as tilde from '~/util/text';\nimport * as based from 'util/text';\nimport * as other from '@util/text';\nimport * as at from '@/util/text';\nexport const a = lib.shape('a'); // am-paths\nexport const b = tilde.shape('a'); // am-tilde\nexport const c = based.shape('a'); // am-dependency\nexport const d = other.shape('a'); // am-scope\nexport const e = at.shape('a'); // am-at\n",
            ),
            (
                "src/other/b.ts",
                "import * as based from 'app/kit';\nimport * as esm from 'app/kit/cut.js';\nimport * as dom from 're-dom';\nexport const g = based.kitted('a'); // am-base-url\nexport const h = based.chop('a'); // am-barrel\nexport const i = esm.chop('a'); // am-esm\nexport const j = dom.chop('a'); // am-prefix\n",
            ),
            (
                "src/app/kit/index.ts",
                "export * from './cut';\nexport function kitted(a: string) { return a; }\n",
            ),
            (
                "src/app/kit/cut.ts",
                "export function chop(a: string) { return a; }\n",
            ),
        ],
        checks: &[
            Has("shape", "// am-paths", "exact"),
            Has("shape", "// am-tilde", "exact"),
            Has("shape", "// am-at", "exact"),
            Has("shape", "// am-dependency", "probable"),
            Has("shape", "// am-scope", "probable"),
            Has("weigh", "// am-package", "exact"),
            Has("weigh", "// am-value", "probable"),
            Has("kitted", "// am-base-url", "exact"),
            Has("chop", "// am-barrel", "exact"),
            Has("chop", "// am-esm", "exact"),
            Has("chop", "// am-prefix", "probable"),
        ],
    },
    Case {
        lang: "rust-spec-blanket-param",
        files: &[(
            "src/lib.rs",
            "pub trait Sink {\n    fn data(&mut self) {}\n}\nimpl<'a, S: Sink> Sink for &'a mut S {\n    fn data(&mut self) {}\n}\npub struct Core<S> {\n    sink: S,\n}\nimpl<S: Sink> Core<S> {\n    pub fn run(&mut self) {\n        self.sink.data(); // z-param\n    }\n}\n",
        )],
        checks: &[Has("Sink.data", "// z-param", "hierarchy")],
    },
    Case {
        lang: "rust-spec-generic-trait-impls",
        files: &[(
            "src/lib.rs",
            "pub struct Cents(pub i64);\npub struct Euros(pub i64);\npub struct Money(pub i64);\nimpl From<Cents> for Money {\n    fn from(c: Cents) -> Money { Money(c.0) }\n}\nimpl From<Euros> for Money {\n    fn from(e: Euros) -> Money { Money(e.0) }\n}\npub fn generic<T>(t: T) -> Money\nwhere\n    Money: From<T>,\n{\n    Money::from(t) // g-open\n}\npub fn concrete(c: Cents) -> Money {\n    Money::from(c) // g-param\n}\npub fn built() -> Money {\n    Money::from(Euros(2)) // g-built\n}\n",
        )],
        checks: &[
            Has("Money.from", "// g-open", "probable: Money"),
            Not("Money.from", "// g-open", "exact"),
            Has("Money.from", "// g-param", "exact: Money"),
            Has("Money.from", "// g-built", "exact: Money"),
        ],
    },
    Case {
        lang: "rust-spec-inherent-override",
        files: &[(
            "src/lib.rs",
            "pub trait Describe {\n    fn describe(&self);\n}\npub trait Shape {\n    fn area(&self) -> f64;\n    fn show(&self) {}\n}\npub trait Go {\n    fn go(&self);\n}\npub struct Order;\nimpl Order {\n    pub fn describe(&self) {}\n    pub fn go(&mut self) {}\n}\nimpl Describe for Order {\n    fn describe(&self) {}\n}\nimpl Go for Order {\n    fn go(&self) {}\n}\npub struct Circle;\npub struct Square;\nimpl Shape for Circle {\n    fn area(&self) -> f64 { 1.0 }\n}\nimpl Shape for Square {\n    fn area(&self) -> f64 { 2.0 }\n    fn show(&self) {}\n}\npub fn run(mut o: Order) {\n    o.describe(); // i-same\n    Describe::describe(&o); // i-path\n    o.go(); // i-step\n    Order::go(&mut o); // i-type-path\n    Circle.show(); // o-default\n    Square.show(); // o-override\n    Square.area(); // o-required\n}\n",
        )],
        checks: &[
            Not("Describe.describe", "// i-same", ""),
            Not("Go.go", "// i-type-path", ""),
            Not("Shape.show", "// o-override", ""),
            Has("Order.describe", "// i-same", "exact: Order"),
            Has("Describe.describe", "// i-path", "hierarchy"),
            Has("Go.go", "// i-step", "hierarchy: Order via hierarchy"),
            Has("Shape.show", "// o-default", "exact: Circle"),
            Has("Square.show", "// o-override", "exact: Square"),
            Has(
                "Shape.area",
                "// o-required",
                "hierarchy: Square via hierarchy",
            ),
        ],
    },
    Case {
        lang: "rust-spec-cfg-fns",
        files: &[(
            "src/lib.rs",
            "#[cfg(unix)]\npub fn platform() {}\n#[cfg(not(unix))]\npub fn platform() {}\npub fn single() {}\npub fn run() {\n    platform(); // c-two\n    single(); // c-one\n}\n",
        )],
        checks: &[
            Has("platform", "// c-two", "probable: direct call"),
            Not("platform", "// c-two", "exact"),
            Has("single", "// c-one", "exact: direct call"),
        ],
    },
    Case {
        lang: "rust-spec-bare-shadow",
        files: &[(
            "src/lib.rs",
            "pub fn helper() {}\npub fn run() {\n    helper(); // s-before\n    let helper = || 1;\n    helper(); // s-let\n}\npub fn param(helper: fn()) {\n    helper(); // s-param\n}\n",
        )],
        checks: &[
            Not("helper", "// s-let", ""),
            Not("helper", "// s-param", ""),
            Has("helper", "// s-before", "exact: direct call"),
        ],
    },
    Case {
        lang: "rust-spec-type-paths",
        files: &[(
            "src/lib.rs",
            "pub struct Order(pub u32);\nimpl Order {\n    pub fn new() -> Order { Order(1) }\n    pub fn total(&self) -> u32 { self.0 }\n}\nimpl Default for Order {\n    fn default() -> Order { Order(2) }\n}\npub struct Invoice;\nimpl Invoice {\n    pub fn total(&self) -> u32 { 0 }\n}\npub trait Hello {\n    fn hello(&self) {}\n}\nimpl Hello for u8 {}\npub fn run() {\n    let v = Vec::<Order>::new();\n    v[0].total(); // t-turbofish\n    let w = std::iter::once(Order(3)).collect::<Vec<Order>>();\n    w[0].total(); // t-collect\n    <Order as Default>::default().total(); // t-qself\n    <Order>::new(); // t-bracket\n    7u8.hello(); // t-literal\n}\n",
        )],
        checks: &[
            Has("Order.total", "// t-turbofish", "exact: Order"),
            Has("Order.total", "// t-collect", "exact: Order"),
            Has("Order.default", "// t-qself", "exact: Order"),
            Has("Order.total", "// t-qself", "exact: Order"),
            Has("Order.new", "// t-bracket", "exact: Order"),
            Has("Hello.hello", "// t-literal", "exact: u8"),
            Not("Order.new", "Vec::<Order>::new()", ""),
            Not("Invoice.total", "// t-turbofish", ""),
        ],
    },
    Case {
        lang: "rust-spec-use-alias-call",
        files: &[(
            "src/lib.rs",
            "mod a {\n    pub fn fa() {}\n    pub fn ga() {}\n}\nmod reexp {\n    pub use crate::a::ga as gg;\n}\nmod user {\n    use crate::a::fa as renamed;\n    use crate::reexp::*;\n    pub fn run() {\n        renamed(); // r-alias\n        gg(); // r-reexport\n    }\n}\n",
        )],
        checks: &[
            Has("fa", "// r-alias", "exact: direct call"),
            Has("ga", "// r-reexport", "exact: direct call"),
            Not("ga", "// r-alias", ""),
            Not("fa", "// r-reexport", ""),
        ],
    },
    Case {
        lang: "rust-spec-module-scope",
        files: &[(
            "src/lib.rs",
            "mod my {\n    pub struct Vec;\n    impl Vec {\n        pub fn new() -> Vec { Vec }\n    }\n}\nmod uses_my {\n    use crate::my::Vec;\n    pub fn run() {\n        let _v = Vec::new(); // p-mine\n    }\n}\nmod uses_std {\n    pub fn run() {\n        let _v: Vec<u8> = Vec::new(); // p-std\n    }\n}\npub mod traits {\n    pub trait Label { fn name(&self); }\n    pub trait Tag { fn name(&self); }\n    pub trait Hello { fn hello(&self) {} }\n}\npub struct Order;\nimpl traits::Label for Order { fn name(&self) {} }\nimpl traits::Tag for Order { fn name(&self) {} }\nimpl traits::Hello for u8 {}\nmod only_label {\n    use crate::traits::Label;\n    pub fn run(o: &crate::Order) {\n        o.name(); // s-label\n    }\n}\nmod only_tag {\n    use crate::traits::Tag as _;\n    use crate::traits::Hello as _;\n    pub fn run(o: &crate::Order) {\n        o.name(); // s-tag\n        7u8.hello(); // s-literal\n    }\n}\n",
        )],
        checks: &[
            Not("Vec.new", "// p-std", ""),
            Not("Tag.name", "// s-label", ""),
            Not("Label.name", "// s-tag", ""),
            Has("Vec.new", "// p-mine", "exact: Vec"),
            Has("Label.name", "// s-label", "hierarchy"),
            Has("Tag.name", "// s-tag", "hierarchy"),
            Has("Hello.hello", "// s-literal", "exact: u8"),
        ],
    },
    Case {
        lang: "access-scan-comments",
        files: &[
            (
                "Num.cs",
                "class Num { public int Value; }\nclass U {\n    // doc: Num.Value is read below (c-comment)\n    string S() { return \"Num.Value\"; } // c-string\n    int F(Num n) { return n.Value; } // c-code\n}\n",
            ),
            (
                "JNum.java",
                "class JNum { int value; }\nclass JU {\n    /* JNum.value in a block comment (j-comment) */\n    String s() { return \"JNum.value\"; } // j-string\n    int f(JNum n) { return n.value; } // j-code\n}\n",
            ),
            (
                "num.ts",
                "class TNum { value = 0; }\n// TNum.value in a comment (t-comment)\nconst t = \"TNum.value\"; // t-string\nfunction g(n: TNum) { return `TNum.value ${n.value}`; } // t-template\nfunction f(n: TNum) { return n.value; } // t-code\n",
            ),
            (
                "num.go",
                "package p\n\ntype GNum struct{ Value int }\n\n// GNum.Value in a comment (g-comment)\nvar s = \"GNum.Value\" // g-string\nfunc f(n GNum) int { return n.Value } // g-code\n",
            ),
            (
                "num.rs",
                "pub struct RNum { pub value: i32 }\n// RNum.value in a comment (r-comment)\npub fn s() -> &'static str { \"RNum.value\" } // r-string\npub fn f(n: RNum) -> i32 { n.value } // r-code\n",
            ),
        ],
        checks: &[
            Not("Num.Value", "c-comment", ""),
            Not("Num.Value", "// c-string", ""),
            Not("JNum.value", "j-comment", ""),
            Not("JNum.value", "// j-string", ""),
            Not("TNum.value", "t-comment", ""),
            Not("TNum.value", "// t-string", ""),
            Not("GNum.Value", "g-comment", ""),
            Not("GNum.Value", "// g-string", ""),
            Not("RNum.value", "r-comment", ""),
            Not("RNum.value", "// r-string", ""),
            Has("TNum.value", "// t-template", "(param)"),
            Has("Num.Value", "// c-code", "access: Num (param)"),
            Has("JNum.value", "// j-code", "access: JNum (param)"),
            Has("TNum.value", "// t-code", "access: TNum (param)"),
            Has("GNum.Value", "// g-code", "access: GNum (param)"),
            Has("RNum.value", "// r-code", "access: RNum (param)"),
        ],
    },
    Case {
        lang: "java-spec-lambdas",
        files: &[(
            "L.java",
            "class L {\n  static class C1 { void m() {} }\n  static class C2 { void m() {} }\n  static class Pa { void m() {} }\n  interface Cons<T> { void acc(T t); }\n  static void run(Cons<C1> k) { k.acc(new C1()); }\n  static <T> void each(T t, Cons<T> k) { k.acc(t); }\n  void go() {\n    Runnable r1 = new C1()::m; // i-mref\n    Cons<Pa> l3 = (var z) -> z.m(); // i-var\n    Cons<C2> l1 = y -> y.m(); // i-local\n    run(c -> c.m()); // i-arg\n    each(new C2(), c -> c.m()); // i-infer\n  }\n}\n",
        )],
        checks: &[
            Has("C1.m", "// i-mref", "exact: method ref: C1"),
            Has("Pa.m", "// i-var", "exact: Pa"),
            Has("C2.m", "// i-local", "exact: C2"),
            Has("C1.m", "// i-arg", "exact: C1"),
            Has("C2.m", "// i-infer", "exact: C2"),
            Not("C1.m", "// i-infer", ""),
        ],
    },
    Case {
        lang: "java-spec-simple-names",
        files: &[
            (
                "lib/Lib.java",
                "package lib;\npublic class Lib {\n  public static void sf() {}\n  public static void sg() {}\n}\n",
            ),
            (
                "app/One.java",
                "package app;\nimport static lib.Lib.sf;\nclass One {\n  static void sf(int x) {}\n  void run() { sf(1); } // b-shadow\n}\n",
            ),
            (
                "app/All.java",
                "package app;\nimport static lib.Lib.*;\nclass All {\n  void run() { sg(); } // b-demand\n}\n",
            ),
            (
                "app/N.java",
                "package app;\nclass N {\n  static class Base { void hm() {} }\n  static class Thread { void start() {} }\n  void hm() {}\n  static void n() {}\n  class Inner extends Base {\n    void t() { hm(); } // b-inherited\n  }\n  void anon() {\n    new Base() { void x() { hm(); } }; // b-anon\n    new Base() { void x() { n(); } }; // b-anon-outer\n    new Base() { void hm() {} }.hm(); // b-anon-recv\n    new Thread().start(); // b-member\n    java.lang.Thread real = new java.lang.Thread(() -> {});\n    real.start(); // b-fqn\n  }\n}\n",
            ),
        ],
        checks: &[
            Has("Base.hm", "// b-inherited", "exact: Base"),
            Not("N.hm", "// b-inherited", ""),
            Has("Base.hm", "// b-anon", "exact: Base"),
            Not("N.hm", "// b-anon", ""),
            Has("N.n", "// b-anon-outer", "exact: N"),
            Has("One.sf", "// b-shadow", "exact: One"),
            Not("Lib.sf", "// b-shadow", ""),
            Has("Lib.sg", "// b-demand", "exact: Lib"),
            Has("Base.hm", "// b-anon-recv", "hierarchy"),
            Not("Base.hm", "// b-anon-recv", "exact"),
            Has("Thread.start", "// b-member", "exact: Thread"),
            Not("Thread.start", "// b-fqn", ""),
        ],
    },
    Case {
        lang: "java-spec-pattern-records",
        files: &[(
            "R.java",
            "class C1 { boolean t() { return true; } }\nclass C2 { boolean t() { return true; } }\nrecord Pt(C1 a, int k) {}\nclass R {\n  static C2 p = new C2();\n  void guard(Object o) {\n    switch (o) {\n      case Pt(C1 p, int k) when p.t() -> { } // c-record-guard\n      case Pt(C1 p, int k) -> p.t(); // c-record-body\n      default -> p.t(); // c-default\n    }\n    if (o instanceof Pt(C1 q, int k) && q.t()) { } // c-record-inst\n    switch (o) {\n      case C2 c when o instanceof Pt(C1 x, int k) -> x.t(); // c-guard-inst\n      default -> { }\n    }\n  }\n}\n",
        )],
        checks: &[
            Has("C1.t", "// c-record-guard", "exact: C1"),
            Not("C2.t", "// c-record-guard", ""),
            Has("C1.t", "// c-record-body", "exact: C1"),
            Has("C2.t", "// c-default", "exact: C2"),
            Has("C1.t", "// c-record-inst", "exact: C1"),
            Has("C1.t", "// c-guard-inst", "exact: C1"),
        ],
    },
    Case {
        lang: "java-spec-pattern-statements",
        files: &[(
            "Q.java",
            "class C1 { boolean t() { return true; } }\nclass C2 { boolean t() { return true; } }\nclass Q {\n  static C2 p = new C2();\n  Q(Object o) {\n    if (!(o instanceof C1 p)) return;\n    p.t(); // b-ctor\n  }\n  void early(Object o) {\n    if (!(o instanceof C1 p)) {\n      throw new IllegalStateException();\n    }\n    p.t(); // b-after-throw\n  }\n  void block(Object o) {\n    { if (!(o instanceof C1 p)) return; p.t(); } // b-in-block\n    p.t(); // b-after-block\n  }\n  void label(Object o) {\n    lbl: { if (!(o instanceof C1 p)) break lbl; p.t(); } // b-label\n  }\n  void elseExit(Object o) {\n    if (o instanceof C1 p) { } else { return; }\n    p.t(); // b-else-exit\n  }\n  void completes(Object o) {\n    if (!(o instanceof C1 p)) { System.out.println(); }\n    p.t(); // b-completes\n  }\n  void loopBreak(Object o) {\n    while (!(o instanceof C1 p)) { if (o == null) break; o = new C1(); }\n    p.t(); // b-while-break\n  }\n  void tryExit(Object o) {\n    if (!(o instanceof C1 p)) { try { return; } finally { } }\n    p.t(); // b-try\n  }\n}\n",
        )],
        checks: &[
            Has("C1.t", "// b-ctor", "exact: C1"),
            Has("C1.t", "// b-after-throw", "exact: C1"),
            Has("C1.t", "// b-in-block", "exact: C1"),
            Not("C2.t", "// b-in-block", ""),
            Has("C2.t", "// b-after-block", "exact: C2"),
            Has("C1.t", "// b-label", "exact: C1"),
            Has("C1.t", "// b-else-exit", "exact: C1"),
            Has("C2.t", "// b-completes", "exact: C2"),
            Has("C2.t", "// b-while-break", "exact: C2"),
            Not("C1.t", "// b-while-break", ""),
            Has("C1.t", "// b-try", "exact: C1"),
        ],
    },
    Case {
        lang: "java-spec-pattern-branches",
        files: &[(
            "P.java",
            "class C1 { boolean t() { return true; } }\nclass C2 { boolean t() { return true; } }\nclass P {\n  static C2 p = new C2();\n  void inst(Object o) {\n    if (o instanceof C1 p) p.t(); // a-then\n    else p.t(); // a-else\n  }\n  void cond(Object o) {\n    boolean b = o instanceof C1 p ? false : p.t(); // a-cond-false\n    boolean c = !(o instanceof C1 p) ? p.t() : false; // a-not-true\n    boolean d = !(o instanceof C1 p) || p.t(); // a-or\n    boolean e = o instanceof C1 p && p.t(); // a-and\n  }\n  void loops(Object o) {\n    for (int i = 0; o instanceof C1 p && i < 1; i++) { p.t(); } // a-for-body\n    p.t(); // a-after-for\n    while (!(o instanceof C1 p)) { o = new C1(); }\n    p.t(); // a-after-while\n  }\n}\n",
        )],
        checks: &[
            Has("C1.t", "// a-then", "exact: C1"),
            Has("C2.t", "// a-else", "exact: C2"),
            Not("C1.t", "// a-else", ""),
            Has("C2.t", "// a-cond-false", "exact: C2"),
            Has("C2.t", "// a-not-true", "exact: C2"),
            Not("C1.t", "// a-not-true", ""),
            Has("C1.t", "// a-or", "exact: C1"),
            Has("C1.t", "// a-and", "exact: C1"),
            Has("C1.t", "// a-for-body", "exact: C1"),
            Has("C2.t", "// a-after-for", "exact: C2"),
            Has("C1.t", "// a-after-while", "exact: C1"),
        ],
    },
    Case {
        lang: "java-spec-overload-phases",
        files: &[(
            "O.java",
            r##"class A { }
class B extends A { }
class O {
  O(int x) {}
  O(int... xs) {}
  static void st(long a) {}
  static void st(Integer a) {}
  static void vr(int... a) {}
  static void vr(Object a) {}
  static void ms(A a) {}
  static void ms(B b) {}
  void run() {
    new O(1); // d-ctor-one
    new O(1, 2); // d-ctor-two
    st(1); // d-strict
    vr(1); // d-loose
    vr(1, 2); // d-varargs
    A a = new B();
    ms(a); // d-declared
    ms(null); // d-null
  }
}
"##,
        )],
        checks: &[
            Def("O.O(int...)", "O(int... xs)"),
            Not("O.O(int)", "// d-ctor-two", ""),
            Has("O.O(int...)", "// d-ctor-two", "exact"),
            Has("O.vr(Object)", "// d-loose", "exact"),
            Has("O.O(int)", "// d-ctor-one", "exact"),
            Not("O.O(int...)", "// d-ctor-one", ""),
            Has("O.st(long)", "// d-strict", "exact"),
            Not("O.st(Integer)", "// d-strict", ""),
            Not("O.vr(int...)", "// d-loose", ""),
            Has("O.vr(int...)", "// d-varargs", "exact"),
            Has("O.ms(A)", "// d-declared", "exact"),
            Not("O.ms(B)", "// d-declared", ""),
            Has("O.ms(B)", "// d-null", "exact"),
            Not("O.ms(A)", "// d-null", ""),
        ],
    },
    Case {
        lang: "java-spec-qualified-names",
        files: &[
            (
                "util/Util.java",
                "package util;\npublic class Util { public static void f() {} }\n",
            ),
            (
                "util/deep/Deep.java",
                "package util.deep;\npublic class Deep {\n  public static void g() {}\n  public static class Nest { public static void k() {} }\n}\n",
            ),
            (
                "Q.java",
                "class Q {\n  void run() {\n    util.Util.f(); // c-pkg\n    util.deep.Deep.g(); // c-qpkg\n    util.deep.Deep.Nest.k(); // c-nest\n  }\n}\n",
            ),
            (
                "Imp.java",
                "Helper h = new Helper();\nclass Helper { void hm() {} }\nvoid main() {\n  h.hm(); // c-implicit\n}\n",
            ),
        ],
        checks: &[
            Has("Util.f", "// c-pkg", "exact: Util"),
            Has("Deep.g", "// c-qpkg", "exact: Deep"),
            Has("Nest.k", "// c-nest", "exact: Nest"),
            Has("Helper.hm", "// c-implicit", "exact: Helper"),
        ],
    },
    Case {
        lang: "java-spec-inherited-members",
        files: &[(
            "E.java",
            "class E {\n  static class A { void inh() {} void m() {} }\n  static class B extends A { void m() {} }\n  static class C extends B {}\n  interface I { void im(); }\n  interface J extends I { void jm(); }\n  interface DI { default void dm() {} }\n  static class K implements DI {}\n  static class CW { public void dm() {} }\n  static class CX extends CW implements DI {}\n  static class P {\n    private void pv() {}\n    void callPv() { pv(); } // e-priv-up\n  }\n  static class Q extends P { void pv() {} }\n  static void run(J j) {\n    B b = new B();\n    b.inh(); // e-inh1\n    new C().inh(); // e-inh2\n    b.m(); // e-over\n    j.im(); // e-iface\n    new K().dm(); // e-default\n    new CX().dm(); // e-classwins\n    Q q = new Q();\n    q.pv(); // e-priv-down\n  }\n}\n",
        )],
        checks: &[
            Has("A.inh", "// e-inh1", "exact: inherited by B"),
            Has("A.inh", "// e-inh2", "exact: inherited by C"),
            Has("A.m", "// e-over", "hierarchy"),
            Has("I.im", "// e-iface", "exact: inherited by J"),
            Has("DI.dm", "// e-default", "exact: inherited by K"),
            Not("DI.dm", "// e-classwins", ""),
            Has("CW.dm", "// e-classwins", "exact: inherited by CX"),
            Not("P.pv", "// e-priv-down", ""),
            Not("Q.pv", "// e-priv-up", ""),
        ],
    },
    Case {
        lang: "java-spec-static-members",
        files: &[(
            "S.java",
            "class S {\n  static class C1 { void m() {} }\n  static class Sa { static void sm() {} }\n  static class Sb extends Sa { static void sm() {} }\n  static class Sc extends Sb {}\n  interface I { C1 K = new C1(); default void dm() {} }\n  interface JJ extends I { default void dm() {} }\n  static class Impl implements JJ {\n    public void dm() { JJ.super.dm(); } // f-super\n    void k() { K.m(); } // f-const-inh\n  }\n  static void run() {\n    Sb.sm(); // f-hide\n    Sc.sm(); // f-hide-inh\n    Sa a = new Sb();\n    a.sm(); // f-static-decl\n    I.K.m(); // f-const\n  }\n}\n",
        )],
        checks: &[
            Not("Sa.sm", "// f-hide", ""),
            Has("Sb.sm", "// f-hide-inh", "exact: inherited by Sc"),
            Not("Sb.sm", "// f-static-decl", ""),
            Not("I.dm", "// f-super", ""),
            Has("JJ.dm", "// f-super", "exact: JJ (super)"),
            Has("C1.m", "// f-const", "exact: C1"),
            Has("C1.m", "// f-const-inh", "exact: C1"),
        ],
    },
    Case {
        lang: "java-spec-generic-inference",
        files: &[(
            "G.java",
            "class G {\n  static class C1 { void m() {} }\n  static class C2 { void m() {} }\n  static class Ab { void n() {} }\n  interface Jx { void jm(); }\n  static class AJ extends Ab implements Jx { public void jm() {} }\n  static class Box<T> {\n    T item;\n    Box(T t) { item = t; }\n    T get() { return item; }\n    <R> Box<R> map(R r) { return new Box<>(r); }\n  }\n  static <T> T id(T t) { return t; }\n  static <T extends Ab & Jx> void inter(T t) {\n    t.jm(); // g-inter\n    t.n(); // g-inter-n\n  }\n  static void run() {\n    id(new C1()).m(); // g-infer\n    G.<C2>id(new C2()).m(); // g-explicit\n    Box<C1> b1 = new Box<>(new C1());\n    b1.map(new C2()).get().m(); // g-map\n  }\n}\n",
        )],
        checks: &[
            Has("C1.m", "// g-infer", "exact: C1"),
            Not("C2.m", "// g-infer", ""),
            Has("C2.m", "// g-map", "exact: C2"),
            Not("C1.m", "// g-map", ""),
            Has("C2.m", "// g-explicit", "exact: C2"),
            Not("C1.m", "// g-explicit", ""),
            Has("Jx.jm", "// g-inter", "exact: Jx"),
            Has("AJ.jm", "// g-inter", "hierarchy"),
            Has("Ab.n", "// g-inter-n", "exact: Ab"),
        ],
    },
    Case {
        lang: "java-spec-expression-types",
        files: &[(
            "H.java",
            "class H {\n  static class C1 { void m() {} }\n  static class C2 { void m() {} }\n  static class Pa { void m() {} }\n  static class Pb extends Pa { void m() {} }\n  static class Res implements AutoCloseable {\n    void use() {}\n    public void close() {}\n  }\n  static void run(boolean flag, int k) throws Exception {\n    (flag ? new Pb() : new Pa()).m(); // h-cond\n    C1 y;\n    (y = new C1()).m(); // h-assign\n    var r = switch (k) { case 1 -> new C2(); default -> { yield new C2(); } };\n    r.m(); // h-switch\n    new C2[] {new C2()}[0].m(); // h-array\n    try (var res = new Res()) { res.use(); } // h-twr\n  }\n}\n",
        )],
        checks: &[
            Has("Pa.m", "// h-cond", "exact: Pa"),
            Has("Pb.m", "// h-cond", "hierarchy"),
            Has("C1.m", "// h-assign", "exact: C1"),
            Has("C2.m", "// h-array", "exact: C2"),
            Has("C2.m", "// h-switch", "exact: C2"),
            Has("Res.use", "// h-twr", "exact: Res"),
        ],
    },
    Case {
        lang: "java-spec-implicit-members",
        files: &[(
            "R.java",
            "import java.lang.annotation.Retention;\nimport java.lang.annotation.RetentionPolicy;\n\nclass R {\n  static class C1 { void m() {} }\n  enum Op {\n    ADD(\"+\") { int ap(int x) { return x; } }, // j-enum-ctor\n    MUL(\"*\"); // j-enum-ctor2\n    Op(String s) {}\n    int ap(int x) { return x; }\n  }\n  record Pt(C1 c, int k) {\n    Pt { } // j-compact\n  }\n  @Retention(RetentionPolicy.RUNTIME)\n  @interface Ann { String value() default \"\"; }\n  @Ann(\"v\") static class T1 {}\n  static void run() {\n    Op.valueOf(\"MUL\").ap(1); // j-valueof\n    Op.values()[0].ap(1); // j-values\n    Pt p = new Pt(new C1(), 3); // j-new-pt\n    p.c().m(); // j-accessor\n    T1.class.getAnnotation(Ann.class).value(); // j-ann\n  }\n}\n",
        )],
        checks: &[
            Has("Op.Op", "// j-enum-ctor", "exact"),
            Has("Op.Op", "// j-enum-ctor2", "exact"),
            Has("Op.ap", "// j-valueof", "exact: Op"),
            Has("Op.ap", "// j-values", "exact: Op"),
            Has("C1.m", "// j-accessor", "exact: C1"),
            Def("Pt.Pt", "R.java:13"),
            Has("Pt.Pt", "// j-new-pt", "exact"),
            Has("Ann.value", "// j-ann", "exact: Ann"),
        ],
    },
    Case {
        lang: "java-spec-type-usages",
        files: &[(
            "T.java",
            "class A {}\nclass B {}\nsealed interface Sh permits Ci, Re {}\nfinal class Ci implements Sh {}\nfinal class Re implements Sh {}\nclass U {\n  void use(Object o) {\n    if (o instanceof A) { } // u-inst\n    Class<?> k = A.class; // u-clit\n    Class<?> j = B.class; // u-other\n    String n = A.class.getName(); // u-clit-recv\n  }\n}\n",
        )],
        checks: &[
            Has("A", "// u-inst", "exact: instanceof"),
            Has("A", "// u-clit", "exact: class literal"),
            Has("A", "// u-clit-recv", "class literal"),
            Not("A", "// u-other", ""),
            Has("Ci", "permits Ci", "exact: permits"),
            Has("Re", "permits Ci", "exact: permits"),
            Not("Sh", "permits Ci", ""),
        ],
    },
    // Handbook "Narrowing > Assignments": an assignment narrows a union-declared variable.
    Case {
        lang: "ts-spec-assignment-narrowing",
        files: &[(
            "a.ts",
            "class A { m(): void {} }\nclass B { m(): void {} }\nfunction make(): A | B { return new B(); }\nfunction run(c: boolean): void {\n  let x: A | B = new A();\n  x.m(); // a-init\n  x = new B();\n  x.m(); // a-assigned\n  if (c) {\n    x = new A();\n    x.m(); // a-branch\n  }\n  x.m(); // a-after\n  x = make();\n  x.m(); // a-reset\n  let w = new A();\n  w = new B();\n  w.m(); // a-plain\n}\nfunction param(p: A | B): void {\n  p = new B();\n  p.m(); // a-param\n}\n",
        )],
        checks: &[
            Has("A.m", "// a-init", "exact: A"),
            Not("B.m", "// a-init", ""),
            Has("B.m", "// a-assigned", "exact: B"),
            Not("A.m", "// a-assigned", ""),
            Has("A.m", "// a-branch", "exact: A"),
            Has("A.m", "// a-after", "probable: A"),
            Has("B.m", "// a-after", "probable: B"),
            Has("B.m", "// a-reset", "probable: B"),
            Has("B.m", "// a-plain", "exact: B"),
            Has("B.m", "// a-param", "exact: B"),
            Not("A.m", "// a-param", ""),
        ],
    },
    // Handbook "instanceof narrowing": the else branch of a declared union loses the tested class.
    Case {
        lang: "ts-spec-instanceof-else",
        files: &[(
            "n.ts",
            "class A { m(): void {} }\nclass B { m(): void {} }\nclass D { m(): void {} }\nfunction inst(x: A | B): void {\n  if (x instanceof A) {\n    x.m(); // i-then\n  } else {\n    x.m(); // i-else\n  }\n}\nfunction three(y: A | B | D): void {\n  if (y instanceof A) {\n    y.m(); // i-three-then\n  } else {\n    y.m(); // i-three-else\n  }\n}\n",
        )],
        checks: &[
            Has("A.m", "// i-then", "exact: A"),
            Not("B.m", "// i-then", ""),
            Has("B.m", "// i-else", "exact: B"),
            Not("A.m", "// i-else", ""),
            Has("B.m", "// i-three-else", "probable: B"),
            Has("D.m", "// i-three-else", "probable: D"),
            Not("A.m", "// i-three-else", ""),
        ],
    },
    // TS "Union Types": a member on `A | B` needs it on every part, so a call that compiles
    // while one part declares it was narrowed to that part; several declaring parts are probable.
    Case {
        lang: "ts-spec-union-receiver",
        files: &[(
            "u.ts",
            "import { Foreign } from \"somelib\";\nclass A { m(): void {} onlyA(): void {} }\nclass B { m(): void {} onlyB(): void {} }\nclass C extends A {}\nfunction uni(v: A | B): void {\n  v.m(); // u-both\n}\nfunction inOp(x: A | B): void {\n  if (\"onlyA\" in x) {\n    x.onlyA(); // u-in-a\n  } else {\n    x.onlyB(); // u-in-b\n  }\n}\nfunction nul(p: A | undefined): void {\n  p?.m(); // u-null\n}\nfunction sub(s: B | C): void {\n  s.onlyA(); // u-sub\n}\nfunction lib(e: A | Foreign): void {\n  e.onlyA(); // u-lib\n}\nclass Holder {\n  item: A | B = new B();\n  run(): void {\n    this.item.onlyB(); // u-field\n  }\n}\n",
        )],
        checks: &[
            Has("A.m", "// u-both", "probable: A"),
            Has("B.m", "// u-both", "probable: B"),
            Has("A.onlyA", "// u-in-a", "exact: A"),
            Has("B.onlyB", "// u-in-b", "exact: B"),
            Not("A.onlyA", "// u-in-b", ""),
            Has("A.m", "// u-null", "exact: A"),
            Has("A.onlyA", "// u-sub", "C"),
            Has("A.onlyA", "// u-lib", "probable: A"),
            Has("B.onlyB", "// u-field", "exact: B"),
        ],
    },
    // TS "Modules": a module receiver reaches only what that module exports (`export *`,
    // `export * as ns`), not every file in its directory.
    Case {
        lang: "ts-spec-module-barrel",
        files: &[
            (
                "lib/a.ts",
                "export function f(): void {}\nexport function g(): void {}\n",
            ),
            (
                "lib/b.ts",
                "export function f(): void {}\nexport function g(): void {}\n",
            ),
            (
                "lib/index.ts",
                "export * from \"./a\";\nexport * as bns from \"./b\";\n",
            ),
            (
                "main.ts",
                "import * as barrel from \"./lib\";\nimport { bns } from \"./lib\";\nbarrel.f(); // m-star\nbns.g(); // m-ns\n",
            ),
        ],
        checks: &[
            Has("lib/a.ts f", "// m-star", "exact"),
            Not("lib/b.ts f", "// m-star", ""),
            Has("lib/b.ts g", "// m-ns", "exact"),
            Not("lib/a.ts g", "// m-ns", ""),
        ],
    },
    // TS "Modules": a bare call through a renamed import binds to the declaration it exports.
    Case {
        lang: "ts-spec-module-alias",
        files: &[
            ("lib/a.ts", "export function g(): void {}\n"),
            ("lib/b.ts", "export function g(): void {}\n"),
            ("lib/index.ts", "export { g as bg } from \"./b\";\n"),
            (
                "d.ts",
                "export default function (): void {}\nexport const named = (): void => {};\nexport { named as renamed };\n",
            ),
            (
                "main.ts",
                "import { g as gee } from \"./lib/a\";\nimport { bg } from \"./lib\";\nimport d, { named, renamed } from \"./d\";\nd();\ngee(); // m-alias\nbg(); // m-re\nnamed(); // m-named\nrenamed(); // m-renamed\n",
            ),
        ],
        checks: &[
            Has("lib/a.ts g", "// m-alias", "exact"),
            Not("lib/b.ts g", "// m-alias", ""),
            Has("lib/b.ts g", "// m-re", "exact"),
            Not("lib/a.ts g", "// m-re", ""),
            Has("d.named", "// m-named", "exact"),
            Has("named", "// m-renamed", "exact"),
        ],
    },
    // TS "Modules": `new X()` of a re-exported, renamed or default class is that declaration's.
    Case {
        lang: "ts-spec-module-reexport-class",
        files: &[
            (
                "lib/a.ts",
                "export class K { m(): void {} }\nexport default class Def { dm(): void {} }\n",
            ),
            ("lib/b.ts", "export class K { m(): void {} }\n"),
            (
                "lib/index.ts",
                "export { K as BK } from \"./b\";\nexport { default as DefAgain } from \"./a\";\n",
            ),
            (
                "main.ts",
                "import { BK, DefAgain } from \"./lib\";\nnew BK().m(); // m-bk\nnew DefAgain().dm(); // m-def\n",
            ),
        ],
        checks: &[
            Has("lib/b.ts K.m", "// m-bk", "exact"),
            Not("lib/a.ts K.m", "// m-bk", ""),
            Has("Def.dm", "// m-def", "exact"),
        ],
    },
    // TS "Modules": `await import("x")` is the module namespace, as `import * as m`.
    Case {
        lang: "ts-spec-module-dynamic-import",
        files: &[
            ("lib/a.ts", "export function f(): void {}\n"),
            ("lib/b.ts", "export function f(): void {}\n"),
            (
                "main.ts",
                "async function dyn(): Promise<void> {\n  const m = await import(\"./lib/a\");\n  m.f(); // m-dyn-local\n  (await import(\"./lib/b\")).f(); // m-dyn-inline\n}\ndyn();\n",
            ),
        ],
        checks: &[
            Has("lib/a.ts f", "// m-dyn-local", "exact"),
            Not("lib/b.ts f", "// m-dyn-local", ""),
            Has("lib/b.ts f", "// m-dyn-inline", "exact"),
            Not("lib/a.ts f", "// m-dyn-inline", ""),
        ],
    },
    // TS "Classes > Inheritance": a member lookup finds the nearest declaration from the
    // receiver's type upward.
    Case {
        lang: "ts-spec-nearest-declaration",
        files: &[(
            "c.ts",
            "interface IA { ia(): void; }\ninterface IB extends IA { ib(): void; }\nclass Base { m(): void {} n(): void {} k(): void {} static s(): void {} }\nclass Derived extends Base { override n(): void {} m(): void {} }\nclass Other extends Base { static s(): void {} }\nfunction mix<T extends new (...a: any[]) => {}>(B: T) { return class extends B { st(): void {} }; }\nclass Mixed extends mix(Base) {}\nfunction run(x: IB, d: Derived): void {\n  d.n(); // c-override\n  d.k(); // c-inherit\n  Derived.s(); // c-static-inherit\n  Other.s(); // c-static-own\n  new Mixed().m(); // c-mixin\n  x.ia(); // c-iface\n}\nclass Side extends Base { m(): void {} }\nconst bb: Base = new Derived();\nbb.m(); // c-virtual\n",
        )],
        checks: &[
            Not("Base.n", "// c-override", ""),
            Has("Derived.n", "// c-override", "exact"),
            Has("Base.k", "// c-inherit", "exact"),
            Has("Derived.k", "// c-inherit", "hierarchy"),
            Has("Derived.k", "// c-inherit", "inherited from Base"),
            Has("Base.s", "// c-static-inherit", "exact"),
            Not("Base.s", "// c-static-own", ""),
            Has("Base.m", "// c-mixin", "exact"),
            Has("IA.ia", "// c-iface", "exact"),
            Has("Base.m", "// c-virtual", "exact"),
            Has("Derived.m", "// c-virtual", "hierarchy"),
            Not("Side.m", "// c-virtual", ""),
        ],
    },
    // TS type aliases, `typeof v`, and indexed access types.
    Case {
        lang: "ts-spec-type-alias-expand",
        files: &[(
            "t.ts",
            "class A { a(): void {} }\nclass B { b(): void {} }\ntype A1 = A;\ntype A2 = A1;\ninterface H { inner: A; list: B[]; }\ntype Inner = H[\"inner\"];\ntype Item = H[\"list\"][number];\nconst inst = new A();\ntype Inst = typeof inst;\nfunction f(x: A2, y: Inner, z: Item, w: Inst): void {\n  x.a(); // t-alias\n  y.a(); // t-index\n  z.b(); // t-elem\n  w.a(); // t-typeof\n}\n",
        )],
        checks: &[
            Has("A.a", "// t-alias", "exact"),
            Has("A.a", "// t-index", "exact"),
            Has("B.b", "// t-elem", "exact"),
            Has("A.a", "// t-typeof", "exact"),
        ],
    },
    // TS union through an alias and intersections.
    Case {
        lang: "ts-spec-union-alias",
        files: &[(
            "s.ts",
            "interface Circle { kind: \"circle\"; r(): void; }\ninterface Square { kind: \"square\"; s(): void; }\ntype Shape = Circle | Square;\nclass A { a(): void {} }\nclass B { b(): void {} }\ntype AB = A & B;\nfunction disc(s: Shape): void {\n  if (s.kind === \"circle\") {\n    s.r(); // s-circle\n  } else {\n    s.s(); // s-square\n  }\n}\nfunction inter(v: AB): void {\n  v.a(); // s-and-a\n  v.b(); // s-and-b\n}\n",
        )],
        checks: &[
            Has("Circle.r", "// s-circle", "exact"),
            Not("Square.s", "// s-circle", ""),
            Has("Square.s", "// s-square", "exact"),
            Has("A.a", "// s-and-a", "exact"),
            Not("B.b", "// s-and-a", ""),
            Has("B.b", "// s-and-b", "exact"),
        ],
    },
    // TS `var` declarations are function-scoped, not block-scoped (ECMA-262 §14.3.2).
    Case {
        lang: "ts-spec-var-scope",
        files: &[(
            "v.ts",
            "class A { a(): void {} }\nclass B { b(): void {} }\nfunction f(): void {\n  if (Math.random() > 0.5) { var v = new A(); }\n  v.a(); // v-if\n  try { var w = new B(); } finally { }\n  w.b(); // v-try\n}\n",
        )],
        checks: &[
            Has("A.a", "// v-if", "exact"),
            Has("B.b", "// v-try", "exact"),
        ],
    },
    // TS tuple indexing returns the element type at that position (Handbook "Tuple Types").
    Case {
        lang: "ts-spec-tuple-index",
        files: &[(
            "t.ts",
            "class A { a(): void {} }\nclass B { b(): void {} }\nconst tup: [A, B] = [new A(), new B()];\ntup[0].a(); // t-0\ntup[1].b(); // t-1\ntup[1].a(); // t-wrong\nconst arr: A[] = [new A()];\narr[0].a(); // t-arr\n",
        )],
        checks: &[
            Has("A.a", "// t-0", "exact"),
            Has("B.b", "// t-1", "exact"),
            Not("A.a", "// t-wrong", "exact"),
            Has("A.a", "// t-arr", "exact"),
        ],
    },
    // TS object/array/tuple destructuring (ECMA-262 §8.6.2).
    Case {
        lang: "ts-spec-destructure",
        files: &[(
            "d.ts",
            "class A { a(): void {} }\nclass B { b(): void {} }\nfunction tp([x, y]: [A, B]): void { x.a(); /* d-px */ y.b(); /* d-py */ }\nconst { oa, ob: rn } = { oa: new A(), ob: new B() };\noa.a(); // d-oa\nrn.b(); // d-rn\nrn.a(); // d-rn-wrong\nconst [a0, ...ar] = [new A(), new A()];\na0.a(); // d-a0\nar[0].a(); // d-rest\nconst tup: [A, B] = [new A(), new B()];\nconst [t0, t1] = tup;\nt1.b(); // d-t1\nt1.a(); // d-t1-wrong\n",
        )],
        checks: &[
            Has("A.a", "d-px", "exact"),
            Has("B.b", "d-py", "exact"),
            Has("A.a", "// d-oa", "exact"),
            Has("B.b", "// d-rn", "exact"),
            Not("A.a", "// d-rn-wrong", "exact"),
            Has("A.a", "// d-a0", "exact"),
            Has("A.a", "// d-rest", "exact"),
            Has("B.b", "// d-t1", "exact"),
            Not("A.a", "// d-t1-wrong", "exact"),
        ],
    },
    // TS `for ... of` array pattern destructuring over `Map` entries and tuple arrays (§14.7.5.7).
    Case {
        lang: "ts-spec-for-of-pattern",
        files: &[(
            "f.ts",
            "class A { a(): void {} }\nclass B { b(): void {} }\nconst m = new Map<string, A>();\nfor (const [k, v] of m) { v.a(); /* f-map */ }\nconst ps: [A, B][] = [];\nfor (const [p, q] of ps) {\n  q.b(); // f-pair\n  q.a(); // f-wrong\n}\n",
        )],
        checks: &[
            Has("A.a", "f-map", "exact"),
            Has("B.b", "f-pair", "exact"),
            Not("A.a", "f-wrong", "exact"),
        ],
    },
    Case {
        lang: "ts-spec-generic-call",
        files: &[(
            "g.ts",
            "class A { a(): void {} }\nclass B { b(): void {} }\nclass C extends A { c(): void {} }\nfunction id<T>(x: T): T { return x; }\nfunction first<T>(xs: T[]): T { return xs[0]; }\nfunction create<T>(c: new () => T): T { return new c(); }\nid(new A()).a(); // g-infer\nid<B>(new B()).b(); // g-explicit\nfirst([new C()]).c(); // g-array\ncreate(A).a(); // g-class\nconst w = id(new B());\nw.b(); // g-local\n",
        )],
        checks: &[
            Has("A.a", "// g-infer", "exact"),
            Has("B.b", "// g-explicit", "exact"),
            Has("C.c", "// g-array", "exact"),
            Has("A.a", "// g-class", "exact"),
            Has("B.b", "// g-local", "exact"),
        ],
    },
    Case {
        lang: "ts-spec-callback-infer",
        files: &[(
            "cb.ts",
            "class A { a(): void {} m(): void {} }\nclass B { m(): void {} }\nfunction compose<T, U>(x: T, f: (t: T) => U): U { return f(x); }\ncompose(new A(), x => x.a()); // cb-a\ncompose(new B(), (x) => x.m()); // cb-b\n",
        )],
        checks: &[
            Has("A.a", "// cb-a", "exact"),
            Has("B.m", "// cb-b", "exact"),
            Not("A.m", "// cb-b", "exact"),
        ],
    },
    Case {
        lang: "ts-spec-generic-default",
        files: &[(
            "dc.ts",
            "class A { a(): void {} }\nclass B { b(): void {} }\ninterface W<T = A> { value: T; }\nconst w1: W = { value: new A() };\nw1.value.a(); // dc-default\nconst w2: W<B> = { value: new B() };\nw2.value.b(); // dc-explicit\n",
        )],
        checks: &[
            Has("A.a", "// dc-default", "exact"),
            Has("B.b", "// dc-explicit", "exact"),
        ],
    },
    Case {
        lang: "ts-spec-callback-own",
        files: &[(
            "cb2.ts",
            "class A { a(): void {} }\nclass Dog { name(): string { return \"\"; } }\nclass Box<T> {\n  constructor(private item: T) {}\n  map<U>(f: (t: T) => U): Box<U> { return new Box(f(this.item)); }\n}\nconst list: A[] = [new A()];\nlist.map((x: A) => { x.a(); return 1; }); // cb2-typed\nlist.forEach(y => y.a()); // cb2-elem\nconst bx = new Box<Dog>(new Dog());\nbx.map(z => z.name()); // cb2-own\n",
        )],
        checks: &[
            Has("A.a", "// cb2-typed", "exact"),
            Has("A.a", "// cb2-elem", "exact"),
            Has("Dog.name", "// cb2-own", "exact"),
        ],
    },
    Case {
        lang: "ts-spec-this",
        files: &[(
            "th.ts",
            "class A { a(): void {} }\nclass Base { chain(): this { return this; } }\nclass Derived extends Base { only(): void {} }\nfunction withThis(this: A): void {\n  this.a(); // th-param\n}\nconst d = new Derived();\nd.chain().only(); // th-type\n",
        )],
        checks: &[
            Has("A.a", "// th-param", "exact"),
            Has("Derived.only", "// th-type", "exact"),
        ],
    },
    Case {
        lang: "ts-spec-bind",
        files: &[(
            "bd.ts",
            "class A { a(): void {} }\nfunction withThis(this: A, n: number): void {}\nconst bound = withThis.bind(new A());\nbound(1); // bd-call\nfunction inst<T>(x: T): T { return x; }\nconst instStr = inst<string>; // bd-inst\n",
        )],
        checks: &[
            Has("withThis", "// bd-call", "probable"),
            Has("inst", "// bd-inst", ""),
        ],
    },
    Case {
        lang: "ts-spec-callable-values",
        files: &[(
            "cv.ts",
            "declare function ghost(): any;\nclass A { a(): void {} }\nclass B { b(): void {} }\ninterface Maker { (x: number): A; }\ninterface Builder { new (): B; }\ntype FnType = (n: number) => B;\ninterface Ops { stop: () => B; }\nconst mk: Maker = ghost();\nconst Bld: Builder = ghost();\nconst ft: FnType = ghost();\nconst ops: Ops = ghost();\nmk(1).a(); // cv-call\nnew Bld().b(); // cv-new\nft(1).b(); // cv-fn\nops.stop().b(); // cv-prop\n",
        )],
        checks: &[
            Has("A.a", "// cv-call", "exact"),
            Has("B.b", "// cv-new", "exact"),
            Has("B.b", "// cv-fn", "exact"),
            Has("B.b", "// cv-prop", "exact"),
        ],
    },
    Case {
        lang: "ts-spec-overload-result",
        files: &[(
            "ov.ts",
            "class A { a(): void {} }\nclass B { b(): void {} }\nfunction over(x: string): A;\nfunction over(x: number): B;\nfunction over(x: string | number): A | B { return new A(); }\nover(\"s\").a(); // ov-s\nover(1).b(); // ov-n\nover(1).a(); // ov-wrong\n",
        )],
        checks: &[
            Has("A.a", "// ov-s", "exact"),
            Has("B.b", "// ov-n", "exact"),
            Not("A.a", "// ov-wrong", "exact"),
        ],
    },
    Case {
        lang: "ts-spec-computed-types",
        files: &[(
            "ct.ts",
            "declare function ghost(): any;\nclass A { a(): void {} }\nclass B { b(): void {} }\ntype Wrap<T> = { [K in keyof T]: T[K] };\nconst wr: Wrap<A> = ghost();\nwr.a(); // ct-map\ntype Elem<T> = T extends (infer U)[] ? U : T;\nconst el: Elem<A[]> = ghost();\nel.a(); // ct-cond\nconst po: Partial<A> = ghost();\npo.a?.(); // ct-partial\nconst pb: Partial<B> = ghost();\npb.a?.(); // ct-other\n",
        )],
        checks: &[
            Has("A.a", "// ct-map", "probable"),
            Has("A.a", "// ct-cond", "probable"),
            Has("A.a", "// ct-partial", "exact"),
            Not("A.a", "// ct-other", ""),
        ],
    },
    Case {
        lang: "ts-spec-generator-iter",
        files: &[(
            "gi.ts",
            "class A { a(): void {} }\nfunction* gen(): Generator<A> { yield new A(); }\nfor (const g of gen()) { g.a(); } // gi-gen\nasync function* ag(): AsyncGenerator<A> { yield new A(); }\nasync function use(): Promise<void> {\n  for await (const x of ag()) { x.a(); } // gi-async\n}\n",
        )],
        checks: &[
            Has("A.a", "// gi-gen", "exact"),
            Has("A.a", "// gi-async", "exact"),
        ],
    },
    Case {
        lang: "ts-spec-index-signature",
        files: &[(
            "ix.ts",
            "class A { a(): void {} }\nclass B { b(): void {} }\nconst rec: Record<string, A> = { k: new A() };\nrec[\"k\"].a(); // ix-rec\nconst dict: { [key: string]: B } = { k: new B() };\ndict.k.b(); // ix-dict\ndict.k.a(); // ix-wrong\n",
        )],
        checks: &[
            Has("A.a", "// ix-rec", "exact"),
            Has("B.b", "// ix-dict", "exact"),
            Not("A.a", "// ix-wrong", "exact"),
        ],
    },
    Case {
        lang: "ts-spec-object-literal",
        files: &[(
            "ob.ts",
            "const obj = {\n  om(): void {},\n  oarrow: (): void => {},\n  child: { deep(): void {} },\n};\nobj.om(); // ob-m\nobj.oarrow(); // ob-a\nobj.child.deep(); // ob-n\nconst sat = { s() {} } satisfies { s(): void };\nsat.s(); // ob-s\nconst plain = { x: 1 };\n",
        )],
        checks: &[
            Has("obj.om", "// ob-m", "exact"),
            Has("obj.oarrow", "// ob-a", "exact"),
            Has("sat.s", "// ob-s", "exact"),
            NoOut("plain", "class"),
        ],
    },
    // The path of a nested type is no object literal's in another language.
    Case {
        lang: "swift-nested-extension-path",
        files: &[(
            "s.swift",
            "struct Foo {\n  struct Bar { func qux() {} }\n}\nextension Foo.Bar { func baz() {} }\nfunc t(b: Foo.Bar) { b.qux() } // sw-path\n",
        )],
        checks: &[Has("Foo.Bar.qux", "// sw-path", "exact")],
    },
    Case {
        lang: "ts-spec-object-nested",
        files: &[(
            "no.ts",
            "export const api = {\n  users: {\n    list(): void {},\n    admin: { drop: (): void => {} },\n  },\n  posts: { list(): void {} },\n};\napi.users.list(); // no-two\napi.users.admin.drop(); // no-three\napi.posts.list(); // no-other\nconst users = { list(): void {} };\nusers.list(); // no-plain\nconst other = { teams: { sync(): void {} } };\nconst last = { teams: { sync(): void {} } } as const;\nother.teams.sync(); // no-sync\nconst ref = other.teams.sync; // no-ref\n",
        )],
        checks: &[
            Has("api.users.list", "// no-two", "exact"),
            Not("api.users.list", "// no-other", ""),
            Not("api.users.list", "// no-plain", ""),
            Has("api.users.admin.drop", "// no-three", "exact"),
            Has("users.list", "// no-plain", "exact"),
            Has("teams.sync", "// no-sync", "exact"),
            Not("last.teams.sync", "// no-ref", ""),
            Has("api.users.list api.posts.list", "// no-two", "exact"),
            Has("api.users.list api.posts.list", "// no-other", "exact"),
        ],
    },
    Case {
        lang: "ts-spec-computed-key",
        files: &[(
            "ck.ts",
            "const obj = { om(): void {}, go(): void {} };\nconst key = \"om\";\nobj[key](); // ck-const\nfunction inner(key: string) { obj[key](); } // ck-param\nfor (const key of [\"go\"]) { obj[key](); } // ck-of\nlet other = \"om\";\nobj[other](); // ck-let\nfunction own() { const key = \"go\"; obj[key](); } // ck-inner\nfunction hoisted(x: boolean) { if (x) { var key = \"go\"; } obj[key](); } // ck-var\nfunction cases(x: number) { switch (x) { case 1: const key = \"go\"; break; case 2: obj[key](); } } // ck-switch\nfunction named() { function key() {} obj[key](); } // ck-fn\nfunction split() { const [key] = \"om\"; obj[key](); } // ck-pattern\n",
        )],
        checks: &[
            Has("obj.om", "// ck-const", "probable"),
            Not("obj.om", "// ck-const", "exact"),
            Not("obj.go", "// ck-const", ""),
            Not("obj.om", "// ck-param", ""),
            Not("obj.om", "// ck-of", ""),
            Not("obj.om", "// ck-let", ""),
            Has("obj.go", "// ck-inner", "probable"),
            Not("obj.om", "// ck-inner", ""),
            Not("obj.om", "// ck-var", ""),
            Not("obj.om", "// ck-switch", ""),
            Not("obj.om", "// ck-fn", ""),
            Not("obj.om", "// ck-pattern", ""),
        ],
    },
    Case {
        lang: "ts-spec-structural",
        files: &[(
            "sc.ts",
            "interface Job { name: string; run(n: number): void; note?: string }\ninterface Loose { run?(n: number): void }\ninterface Open { run(n: number): void; [k: string]: unknown }\nclass Good { name = \"g\"; run(n: number): void {} }\nclass Few { name = \"f\"; run(): void {} }\nclass NoName { run(n: number): void {} }\nclass Arity { name = \"a\"; run(n: number, m: number): void {} }\nclass Kind { name = \"k\"; run(n: string): void {} }\nfunction viaJob(j: Job) { j.run(1); } // sc-job\nfunction viaLoose(j: Loose) { j.run?.(1); } // sc-loose\nfunction viaOpen(j: Open) { j.run(1); } // sc-open\nfunction viaEither(j: Job | string[]) { if (!Array.isArray(j)) j.run(1); } // sc-union\nfunction viaBoth(j: Job & ((x: number) => void)) { j.run(1); } // sc-call\nconst made = () => ({ run: (n: number) => 1 });\nmade().run(1); // sc-literal\nclass Extra { name = \"e\"; run(n: number, more?: string, last = 1): void {} }\nclass Hidden { name = \"h\"; private run(n: number): void {} }\nclass Shared { name = \"s\"; static run(n: number): void {} }\ninterface Many { log(...a: string[]): void }\nclass Strings { log(a: string): void {} }\nclass Numbers { log(a: number): void {} }\nfunction viaMany(m: Many) { m.log(\"x\"); } // sc-rest\n",
        )],
        checks: &[
            Has("Good.run", "// sc-job", "hierarchy"),
            Has("Few.run", "// sc-job", "hierarchy"),
            Has("Good.run", "// sc-union", "probable"),
            Not("NoName.run", "// sc-job", ""),
            Not("Arity.run", "// sc-job", ""),
            Not("Kind.run", "// sc-job", ""),
            Not("Good.run", "// sc-loose", ""),
            Not("Good.run", "// sc-open", ""),
            Not("Good.run", "// sc-call", ""),
            Not("Good.run", "// sc-literal", ""),
            Has("Job.run", "// sc-job", "exact"),
            Has("Extra.run", "// sc-job", "hierarchy"),
            Not("Hidden.run", "// sc-job", ""),
            Not("Shared.run", "// sc-job", ""),
            Not("Gone.run", "// sc-job", ""),
            Has("Strings.log", "// sc-rest", "hierarchy"),
            Not("Numbers.log", "// sc-rest", ""),
        ],
    },
    Case {
        lang: "ts-spec-const-object-import",
        files: &[
            (
                "m.ts",
                "export class X { m(): void {} }\nexport const mod = { make: () => new X() };\n",
            ),
            (
                "u.ts",
                "import { mod } from \"./m\";\nconst x = mod.make();\nx.m(); // ob-imp\n",
            ),
        ],
        checks: &[Has("X.m", "// ob-imp", "exact")],
    },
    Case {
        lang: "ts-spec-namespace-merge",
        files: &[(
            "ns.ts",
            "class Album { label(): void {} }\nnamespace Album { export function build(): Album { return new Album(); } }\nAlbum.build().label(); // nm-chain\nfunction tag(): string { return \"\"; }\nnamespace tag { export function suffix(): void {} }\ntag.suffix(); // nm-fn\n",
        )],
        checks: &[
            Has("Album.label", "// nm-chain", "exact"),
            Has("tag.suffix", "// nm-fn", "exact"),
        ],
    },
    Case {
        lang: "ts-spec-module-augmentation",
        files: &[
            ("aug.ts", "export class Target { base(): void {} }\n"),
            (
                "main.ts",
                "import { Target } from \"./aug\";\ndeclare module \"./aug\" {\n  interface Target { extra(): void; }\n}\nTarget.prototype.extra = function () {};\nnew Target().base(); // ma-base\nnew Target().extra(); // ma-extra\n",
            ),
        ],
        checks: &[
            Has("Target.base", "// ma-base", "exact"),
            Has("Target.extra", "// ma-extra", "exact"),
        ],
    },
    Case {
        lang: "ts-spec-super-decorator",
        files: &[(
            "sd.ts",
            "function logged(target: unknown, ctx: unknown) { return target; }\nclass Base { constructor(t: string) {} }\nclass Derived extends Base {\n  constructor() { super(\"d\"); } // sd-super\n  @logged run(): void {} // sd-deco\n}\nconst plain = new Derived(); // sd-new\n",
        )],
        checks: &[
            Has("Base", "// sd-super", "exact"),
            Has("logged", "// sd-deco", "exact"),
            Not("Base", "// sd-new", ""),
        ],
    },
    Case {
        lang: "ts-spec-accessor-private",
        files: &[(
            "ap.ts",
            "class Base {\n  get g(): number { return 1; }\n  set g(v: number) {}\n  #r(): void {}\n  use(): void { this.#r(); } // ap-priv\n}\nclass Derived extends Base {}\nconst d = new Derived();\nconst g1 = d.g; // ap-read\nd.g = 2; // ap-write\n",
        )],
        checks: &[
            Has("Base.g", "// ap-read", ""),
            Has("Base.g", "// ap-write", ""),
            Has("Base.#r", "// ap-priv", "exact"),
        ],
    },
    Case {
        lang: "ts-spec-global-augmentation",
        files: &[(
            "g.ts",
            "export {};\ndeclare global {\n  interface String { shout(): void; }\n}\nString.prototype.shout = function () {};\n\"x\".shout(); // ga-lit\n",
        )],
        checks: &[Has("String.shout", "// ga-lit", "exact")],
    },
    // A bare free-function query: a typed value's call of the name is its type's method, listed
    // as probable; the module-qualified call is the function's.
    Case {
        lang: "go-bare-free-function-vs-method",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.21\n"),
            ("util/util.go", "package util\n\nfunc Save(n int) {}\n"),
            (
                "repo/repo.go",
                "package repo\n\ntype Repo struct{}\n\nfunc (r *Repo) Save(n int) {}\n\ntype Other struct{}\n",
            ),
            (
                "main.go",
                "package main\n\nimport (\n\t\"example.com/m/repo\"\n\t\"example.com/m/util\"\n)\n\nfunc main() {\n\tr := &repo.Repo{}\n\tr.Save(2)\n\tutil.Save(3)\n\to := &repo.Other{}\n\to.Save(4)\n}\n",
            ),
        ],
        checks: &[
            Has("Save", "util.Save(3)", "[exact"),
            // `Repo.Save` is listed too, and this calls it for sure.
            Has("Save", "r.Save(2)", "[exact"),
            // No listed `Save` is `Other`'s: not the free function, at most likely.
            Has("Save", "o.Save(4)", "[probable"),
            Not("Save", "o.Save(4)", "[exact"),
        ],
    },
    Case {
        lang: "typescript-bare-free-function-vs-method",
        files: &[
            ("util.ts", "export function save(n: number) {}\n"),
            (
                "repo.ts",
                "export class Repo {\n  save(n: number) {}\n}\nexport class Other {}\n",
            ),
            (
                "main.ts",
                "import * as util from './util';\nimport { Other, Repo } from './repo';\nexport function run(r: Repo, o: Other) {\n  r.save(2);\n  util.save(3);\n  o.save(4);\n}\n",
            ),
        ],
        checks: &[
            Has("save", "util.save(3)", "[exact"),
            Has("save", "r.save(2)", "[exact: Repo"),
            Has("save", "o.save(4)", "[probable: Other"),
            Not("save", "o.save(4)", "[exact"),
        ],
    },
    Case {
        lang: "typescript-barrel-private-twin",
        files: &[
            ("lib/a.ts", "export function g(): number { return 1; }\n"),
            ("lib/c.ts", "export function k(): number { return 1; }\n"),
            (
                "lib/barrel.ts",
                "export * from \"./a\";\nfunction g(): number { return 0; }\nexport const local = g(); // t1-local\n",
            ),
            (
                "lib/barrel2.ts",
                "export * from \"./c\";\nexport function k(): number { return 0; }\n",
            ),
            (
                "main.ts",
                "import * as ns from \"./lib/barrel\";\nimport { g as gee } from \"./lib/barrel\";\nimport { k } from \"./lib/barrel2\";\nexport function run(): number {\n  const a = ns.g(); // t1-ns\n  const b = gee(); // t1-renamed\n  return a + b + k(); // t1-own-export\n}\n",
            ),
        ],
        checks: &[
            Has("lib/a.ts g", "// t1-ns", "exact"),
            Has("lib/a.ts g", "// t1-renamed", "exact"),
            Not("lib/barrel.ts g", "// t1-ns", ""),
            Not("lib/barrel.ts g", "// t1-renamed", ""),
            Has("lib/barrel.ts g", "// t1-local", "exact"),
            Not("lib/a.ts g", "// t1-local", ""),
            Has("lib/barrel2.ts k", "// t1-own-export", "exact"),
            Not("lib/c.ts k", "// t1-own-export", ""),
        ],
    },
    Case {
        lang: "typescript-free-fn-binding",
        files: &[
            (
                "svc.ts",
                "export class Item { run(): void {} }\nexport class Other { run(): void {} }\nexport function first<T>(xs: T[]): T { return xs[0]; }\nexport function pick<T>(xs: T[]): T { return xs[0]; }\n",
            ),
            (
                "use.ts",
                "import { Item, Other, pick } from \"./svc\";\nimport { first } from \"lodash\";\nfunction own<T>(xs: T[]): T { return xs[0]; }\nexport function go(items: Item[], others: Other[]) {\n  first(others).run(); // t6-lib\n  pick(items).run(); // t6-rel\n  own(items).run(); // t6-own\n}\n",
            ),
        ],
        checks: &[
            Not("Other.run", "// t6-lib", "exact"),
            Has("Other.run", "// t6-lib", "probable"),
            Has("Item.run", "// t6-rel", "exact"),
            Has("Item.run", "// t6-own", "exact"),
        ],
    },
    Case {
        lang: "typescript-namespace-members",
        files: &[(
            "ns.ts",
            r#"namespace Val {
  export function check(): void {}
  function hidden(): void {}
  export function user(): void { hidden(); } // n-private
  export namespace Inner { export function deep(): void { check(); } } // n-outer
  export const arrow = (): void => {};
  export function callArrow(): void { arrow(); } // n-arrow
  export function param(check: () => void): void { check(); } // n-param
  export function local(): void { const check: () => void = () => {}; check(); } // n-local
  export function nested(): void { function check() {} check(); } // n-nested
}
namespace Val { export function more(): void { check(); } } // n-merged
namespace Val { export function blind(): void { hidden(); } } // n-unexported
namespace Other { export function check(): void {} export function go(): void { check(); } } // n-other
import Check = Val.check;
import Inner = Val.Inner;
Check(); // n-alias
import Arrow = Val.arrow;
Arrow(); // n-arrow-alias
Inner.deep(); // n-same-name
Val.check(); // n-qualified
"#,
        )],
        checks: &[
            Def("Val.hidden", "function hidden()"),
            Has("Val.hidden", "// n-private", "exact"),
            Not("Val.hidden", "// n-unexported", "exact"),
            Has("Val.arrow", "// n-arrow", "exact"),
            Has("Val.arrow", "// n-arrow-alias", "exact"),
            Has("Val.check", "// n-outer", "exact"),
            Has("Val.check", "// n-merged", "exact"),
            Has("Val.check", "// n-alias", "exact"),
            Has("Val.check", "// n-qualified", "exact"),
            Not("Val.check", "// n-param", "exact"),
            Not("Val.check", "// n-local", "exact"),
            Not("Val.check", "// n-nested", "exact"),
            Not("Val.check", "// n-other", ""),
            Has("Other.check", "// n-other", "exact"),
            Not("Other.check", "// n-alias", ""),
            Has("Inner.deep", "// n-same-name", "exact"),
        ],
    },
    Case {
        lang: "java-implicit-class",
        files: &[
            (
                "App.java",
                "class Helper {\n  void run() {}\n}\n\nvoid run() {}\n\nvoid main() {\n  run(); // i-bare\n  this.run(); // i-this\n  new Helper().run(); // i-helper\n}\n",
            ),
            (
                "Frag.java",
                "void run() {}\n\nvoid other() {\n  run(); // i-frag\n}\n",
            ),
        ],
        checks: &[
            Def("App.run", "void run()"),
            Has("App.run", "// i-bare", "exact"),
            Has("App.run", "// i-this", "exact"),
            Not("App.run", "// i-helper", ""),
            Has("Helper.run", "// i-helper", "exact"),
            Not("Helper.run", "// i-bare", ""),
            Not("Frag.run", "// i-frag", "exact"),
        ],
    },
    // tsc: the overload of a method is chosen by the shape of its rest tuple, and gives each
    // callback its parameter; a callback's parameter may be named as what it is passed to.
    Case {
        lang: "ts-rest-tuple-callbacks",
        files: &[(
            "app.ts",
            r#"export class Ctx { text(s: string): void {} }
export class Other { text(s: string): void {} }
type H = (c: Ctx) => void;
type P = (p: Other) => void;
interface Get {
  (path: string, ...handlers: [H, H]): void;
  (path: number, only: P): void;
}
export class App { get!: Get; each(f: (app: Ctx) => void): void {} }
const app = new App();
app.get('/', (c) => { c.text('a') }, (d) => {
  d.text('b'); // rt-second
});
app.get(1, (c) => {
  c.text('c'); // rt-other
});
app.each((app) => {
  app.text('d'); // rt-shadow
});
"#,
        )],
        checks: &[
            Has("Ctx.text", "// rt-second", "exact"),
            Has("Other.text", "// rt-other", "exact"),
            Not("Ctx.text", "// rt-other", ""),
            Has("Ctx.text", "// rt-shadow", "exact"),
            Not("Other.text", "// rt-shadow", ""),
        ],
    },
    // tsc: what a module passes on under its specifier, however the use takes it.
    Case {
        lang: "ts-module-members",
        files: &[
            (
                "m.js",
                "class M { go() {} }\nfunction f() {}\nmodule.exports = { M, f };\n",
            ),
            (
                "one.js",
                "\nconst M = require('./m').M;\nconst f = require('./m').f;\nnew M().go(); // mm-member\nf(); // mm-fn\n",
            ),
            ("app.ts", "export class Shell { open(): void {} }\n"),
            (
                "noise.ts",
                "export class Noise { open(): void {} go(): void {} }\n",
            ),
            (
                "win.ts",
                "import { Shell } from './app';\ndeclare global { interface Window { shell: InstanceType<typeof Shell> } }\nwindow.shell.open(); // mm-global\n",
            ),
            (
                "lazy.ts",
                "const load = () => import('./app');\nexport async function k() {\n  const m = await load();\n  new m.Shell().open(); // mm-lazy\n}\n",
            ),
            (
                "packages/core/package.json",
                "{ \"name\": \"@x/core\", \"main\": \"src/index.ts\" }\n",
            ),
            (
                "packages/core/src/index.ts",
                "export class Core { run(): void {} }\n",
            ),
            (
                "packages/ui/package.json",
                "{ \"name\": \"@x/ui\", \"dependencies\": { \"@x/core\": \"*\" } }\n",
            ),
            (
                "packages/ui/src/index.ts",
                "export { Core } from '@x/core';\n",
            ),
            (
                "packages/ui/src/run.ts",
                "export class Fake { run(): void {} }\n",
            ),
            (
                "packages/ui/src/use.ts",
                "import { Core } from './index';\nnew Core().run(); // mm-package\n",
            ),
        ],
        checks: &[
            Has("M.go", "// mm-member", "exact"),
            Not("Noise.go", "// mm-member", ""),
            Has("f", "// mm-fn", "exact"),
            Has("Shell.open", "// mm-global", "exact"),
            Not("Noise.open", "// mm-global", ""),
            Has("Shell.open", "// mm-lazy", "exact"),
            Has("Core.run", "// mm-package", "exact"),
            Not("Fake.run", "// mm-package", ""),
        ],
    },
    // JavaScript's constructor function; a method an object type writes inside a field's.
    Case {
        lang: "ts-made-by-function",
        files: &[
            (
                "view.js",
                "exports = module.exports = View;\nfunction View(name) { this.name = name; }\nView.prototype.render = function render() {};\n",
            ),
            (
                "use.js",
                "const View = require('./view');\nfunction k() {\n  const v = new View('a'); // mf-new\n  v.render(); // mf-call\n}\n",
            ),
            (
                "nest.ts",
                "export interface Box { inner: { shut(a: string): void } }\nexport class Door { shut(): void {} }\nexport class Lid { shut(n: number): void {} }\nexport function k(b: Box) {\n  b.inner.shut('x'); // mf-nested\n}\n",
            ),
        ],
        checks: &[
            Has("View", "// mf-new", "exact"),
            Has("View.render", "// mf-call", "exact"),
            // tsc 6.0.3: a `Door` fits `inner`, a `Lid` does not.
            Has(
                "Door.shut",
                "// mf-nested",
                "probable: object type by structure",
            ),
            Not("Lid.shut", "// mf-nested", ""),
        ],
    },
    // `declare class`-less names are a library's: an owner of the repository's that shares only
    // the method's name is not called on a URL or a readonly array.
    Case {
        lang: "ts-library-values",
        files: &[(
            "lib.ts",
            r#"export class Bag { includes(x: string): boolean { return true } }
export function toString(x: number): string { return '' }
export class Ctx { names: readonly string[] = []; }
export function k(u: URL, c: Ctx) {
  u.toString(); // lv-url
  c.names.includes('a'); // lv-array
  toString(1); // lv-bare
}
"#,
        )],
        checks: &[
            Not("toString", "// lv-url", ""),
            Not("Bag.includes", "// lv-array", ""),
            Has("toString", "// lv-bare", "exact"),
        ],
    },
    // A field that holds an imported function, called from the class's external template.
    Case {
        lang: "angular-field-function",
        files: &[
            (
                "text.ts",
                "export function translate(a: string): string { return a; }\n",
            ),
            (
                "tag/tag.component.ts",
                "import { Component } from '@angular/core';\nimport { translate } from '../text';\n@Component({ selector: 'app-tag', templateUrl: './tag.html' })\nexport class TagComponent {\n  protected readonly translate = translate;\n}\n",
            ),
            (
                "tag/tag.html",
                "<b data-test=\"b\">{{ translate(name) }}</b>\n",
            ),
        ],
        checks: &[Has("translate", "{{ translate(name) }}", "exact")],
    },
    // A keyword search labels a library's type by its name, without the resolver's marker.
    Case {
        lang: "ts-keyword-library-type",
        files: &[(
            "a.ts",
            "export class Store {\n  items = new Map<string, number>();\n  readItems(k: string) {\n    return this.items.forEach(() => k);\n  }\n}\n",
        )],
        checks: &[Has(
            "store items forEach",
            "this.items.forEach",
            "probable: Map (",
        )],
    },
    // tsc: `Unwrap<Repo[][]>` ends at `Repo`; reading the alias must end too.
    Case {
        lang: "ts-recursive-type",
        files: &[(
            "a.ts",
            r#"export class Repo { save(): void {} }
type Unwrap<T> = T extends Array<infer U> ? Unwrap<U> : T;
type Loop<T> = T extends string ? never : Loop<T[]>;
declare function unwrap<T>(x: T): Unwrap<T>;
export function go(r: Repo[][], l: Loop<Repo>) {
  unwrap(r).save(); // unwrapped
  l.save(); // endless
}
"#,
        )],
        checks: &[Has("Repo.save", "// unwrapped", "probable")],
    },
    // Calls of one function inside each other's arguments, each with its own type.
    Case {
        lang: "ts-nested-generic-calls",
        files: &[(
            "a.ts",
            r#"export class Repo { save(): void {} }
export class Other { save(): void {} }
declare function merge<T, U>(a: T, b: U): T & U;
declare function id<T>(x: T): T;
export class Box<T> { constructor(public item: T) {} }
export function go(r: Repo, o: Other) {
  const x = merge(merge(merge(r, r), merge(r, r)), merge(merge(r, r), merge(r, r)));
  x.save(); // merged
  id(id(r)).save(); // inner-repo
  id(id(o)).save(); // inner-other
  new Box(id(r)).item.save(); // boxed
}
"#,
        )],
        checks: &[
            Has("Repo.save", "// merged", "exact: Repo"),
            Has("Repo.save", "// inner-repo", "exact: Repo"),
            Not("Repo.save", "// inner-other", ""),
            Has("Other.save", "// inner-other", "exact: Other"),
            Has("Repo.save", "// boxed", "exact: Repo"),
        ],
    },
    // tsc: `T1<Repo>` gives a member of type `T` the argument, not the bound of `T`.
    Case {
        lang: "ts-bounded-parameter",
        files: &[(
            "a.ts",
            r#"export class Base { id = 1; }
export class Repo extends Base { save(): void {} }
export class Zed extends Base { save(): void {} }
export abstract class T1<T extends Base> { abstract make(): T; item!: T; }
export function pick<K extends Base>(k: K): K { return k; }
export function go(d: T1<Repo>, r: Repo) {
  d.make().save(); // made
  d.item.save(); // held
  pick(r).save(); // picked
}
"#,
        )],
        checks: &[
            Has("Repo.save", "// made", "exact: Repo"),
            Has("Repo.save", "// held", "exact: Repo"),
            Has("Repo.save", "// picked", "exact: Repo"),
            Not("Zed.save", "// made", ""),
        ],
    },
    // A template in its own file reads the component's members.
    Case {
        lang: "ts-angular-template-member",
        files: &[
            ("svc.ts", "export class Svc { save(): void {} }\n"),
            (
                "c.component.ts",
                "import { Component } from '@angular/core';\nimport { Svc } from './svc';\n@Component({ selector: 'app-c', templateUrl: './c.component.html' })\nexport class CComponent { svc: Svc = new Svc(); }\n",
            ),
            ("c.component.html", "<b (click)=\"svc.save()\">ng-ext</b>\n"),
        ],
        checks: &[Has("Svc.save", "ng-ext", "exact: Svc")],
    },
    // A bare call of a package's function, of a destructured result, of a local function.
    Case {
        lang: "ts-bare-calls-of-no-declaration",
        files: &[
            (
                "a.ts",
                r#"import { tap } from 'rxjs';
import { useCart } from './cart';
export function go(x: any, given: () => void) {
  x.pipe(tap(() => {})); // package
  const { clearAll } = useCart();
  clearAll(); // hook
  const inner = () => 1;
  inner(); // local
  given(); // given
}
"#,
            ),
            (
                "cart.ts",
                "export function useCart() {\n  function clearAll() {}\n  return { clearAll };\n}\n",
            ),
            ("given.ts", "export function given() {}\n"),
        ],
        checks: &[
            Has("tap", "// package", "exact: direct call"),
            Has("clearAll", "// hook", "direct call"),
            Has("inner", "// local", "direct call"),
            Not("given", "// given", ""),
        ],
    },
    // tsc: files without an import or export of their own share their namespaces.
    Case {
        lang: "ts-namespace-files",
        files: &[
            (
                "a.ts",
                "namespace App.Models {\n  export class In { save(): void {} }\n}\n",
            ),
            (
                "b.ts",
                "namespace App.Views {\n  export function one(x: Models.In) { x.save(); } // near\n  export function two(x: App.Models.In) { x.save(); } // full\n}\n",
            ),
        ],
        checks: &[
            Has("In.save", "// near", "exact: In"),
            Has("In.save", "// full", "exact: In"),
        ],
    },
    // tsc 6.0.3: a `Repo` fits `{ save(): void }`, not a type with a member it lacks or an index
    // signature, nor does a private, static or longer `save`; a created library type keeps its
    // arguments.
    Case {
        lang: "ts-object-type-and-created-promise",
        files: &[(
            "a.ts",
            r#"export class Repo { save(): void {} }
export class Hidden { private save(): void {} }
export class Shared { static save(): void {} }
export class Longer { save(n: number): void {} }
export function take(d: { save(): void }) {
  d.save(); // object
}
export function bound<T extends { save(): void; note?: string }>(d: T) {
  d.save(); // constraint
}
export function more(d: { save(): void; load(): void }) {
  d.save(); // more
}
export function loose(d: { save?(): void }) {
  d.save?.(); // loose
}
export function weak(d: { save?(): void } & { note?: string }) {
  d.save?.(); // weak
}
export function open(d: { save(): void; [k: string]: unknown }) {
  d.save(); // open
}
export function go(o: Repo) {
  new Promise<Repo>(res => res(o)).then(r => r.save()); // promised
  for (const x of new Set([o])) x.save(); // untyped-set
}
"#,
        )],
        checks: &[
            Has("save", "// object", "probable"),
            Has(
                "Repo.save",
                "// object",
                "probable: object type by structure",
            ),
            Has(
                "Repo.save",
                "// constraint",
                "probable: object type by structure",
            ),
            Not("Repo.save", "// more", ""),
            Not("Repo.save", "// loose", ""),
            Not("Repo.save", "// weak", ""),
            Not("Repo.save", "// open", ""),
            Not("Hidden.save", "// object", ""),
            Not("Shared.save", "// object", ""),
            Not("Longer.save", "// object", ""),
            Has("Repo.save", "// promised", "exact: Repo"),
            Has("save", "// untyped-set", "unresolved"),
        ],
    },
    // JavaScript: the argument of an argument types the result.
    Case {
        lang: "js-nested-argument",
        files: &[(
            "a.js",
            r#"export class Repo { save() {} }
export class Box { constructor(item) { this.item = item; } }
export function go() {
  Array.from('ab', () => new Repo())[0].save(); // from
}
"#,
        )],
        checks: &[Has("save", "// from", "exact")],
    },
    // tsc: a class expression is a type with members, named by what holds or returns it.
    Case {
        lang: "ts-class-expression",
        files: &[(
            "ce.ts",
            r#"export const Held = class { ping(): void {} };
export class Other { ping(): void {} stamp(): void {} }
export class Base { m(): void {} }
type Ctor = new (...a: any[]) => {};
export function Mixed<T extends Ctor>(B: T) {
  return class extends B { stamp(): void {} };
}
export class Sub extends Mixed(Base) {}
export function k() {
  new Held().ping(); // ce-held
  new Sub().stamp(); // ce-mixed
  new Sub().m(); // ce-base
}
"#,
        )],
        checks: &[
            Has("Held.ping", "// ce-held", "exact"),
            Not("Other.ping", "// ce-held", ""),
            Has("Mixed.stamp", "// ce-mixed", "exact"),
            Not("Other.stamp", "// ce-mixed", ""),
            Has("Base.m", "// ce-base", "exact"),
        ],
    },
    // Renamed and whole-module exports: the use names a different word than the declaration.
    Case {
        lang: "ts-module-value",
        files: &[
            (
                "store.js",
                "class Store { get() {} }\nmodule.exports = Store;\n",
            ),
            (
                "bag.js",
                "class Bag { get() {} }\nmodule.exports = { Sack: Bag };\n",
            ),
            ("eq.ts", "class Eq { get(): void {} }\nexport = Eq;\n"),
            (
                "ren.ts",
                "class Inner { get(): void {} }\nexport { Inner as Outer };\n",
            ),
            (
                "use.js",
                "const S = require('./store');\nconst { Sack } = require('./bag');\nnew S().get(); // mv-whole\nnew Sack().get(); // mv-named\n",
            ),
            (
                "use.ts",
                "import Q = require('./eq');\nimport { Outer } from './ren';\nnew Q().get(); // mv-equals\nnew Outer().get(); // mv-renamed\n",
            ),
        ],
        checks: &[
            Has("Store.get", "// mv-whole", "exact"),
            Not("Bag.get", "// mv-whole", ""),
            Has("Bag.get", "// mv-named", "exact"),
            Not("Store.get", "// mv-named", ""),
            Has("Eq.get", "// mv-equals", "exact"),
            Has("Inner.get", "// mv-renamed", "exact"),
            Not("Eq.get", "// mv-renamed", ""),
        ],
    },
    Case {
        lang: "ts-tuple-array-and-mapped",
        files: &[(
            "tm.ts",
            r#"export class A { go(): void {} }
export class B { go(): void {} }
export type Row = [A, B][];
export type ByKey = { [k: string]: B };
export function k(rows: Row, by: ByKey, m: Map<string, B>) {
  rows[0][0].go(); // tm-first
  for (const [x, y] of rows) {
    y.go(); // tm-loop
  }
  by["k"].go(); // tm-key
  for (const [, v] of m) v.go(); // tm-map
}
"#,
        )],
        checks: &[
            Has("A.go", "// tm-first", "exact"),
            Not("B.go", "// tm-first", ""),
            Has("B.go", "// tm-loop", "exact"),
            Not("A.go", "// tm-loop", ""),
            Has("B.go", "// tm-key", "exact"),
            Has("B.go", "// tm-map", "exact"),
            Not("A.go", "// tm-map", ""),
        ],
    },
    Case {
        lang: "typescript-overload-class-args",
        files: &[(
            "ov.ts",
            "export class A { a(): void {} }\nexport class A2 extends A { a2(): void {} }\nexport class B { b(): void {} }\nexport class RA { run(): void {} }\nexport class RB { run(): void {} }\nexport class RS { run(): void {} }\nexport function conv(x: A): RA;\nexport function conv(x: B): RB;\nexport function conv(x: string): RS;\nexport function conv(x: any): any { return x; }\nexport function useIt(): void {\n  conv(new B()).run(); // t8-second\n  conv(new A()).run(); // t8-first\n  conv(\"s\").run(); // t8-lit\n  conv(new A2()).run(); // t8-sub\n}\n",
        )],
        checks: &[
            Has("RA.run", "// t8-first", "exact"),
            Has("RS.run", "// t8-lit", "exact"),
            Has("RA.run", "// t8-sub", "exact"),
            Not("RB.run", "// t8-first", ""),
            Not("RA.run", "// t8-second", ""),
            Has("RB.run", "// t8-second", "exact"),
            Not("RS.run", "// t8-second", ""),
        ],
    },
    Case {
        lang: "python-bare-free-function-vs-method",
        files: &[
            ("util.py", "def save(n):\n    pass\n"),
            (
                "repo.py",
                "class Repo:\n    def save(self, n):\n        pass\n\n\nclass Other:\n    pass\n",
            ),
            (
                "main.py",
                "import util\nfrom repo import Other, Repo\n\ndef run():\n    r = Repo()\n    r.save(2)\n    util.save(3)\n    o = Other()\n    o.save(4)\n",
            ),
        ],
        checks: &[
            Has("save", "util.save(3)", "[exact"),
            Has("save", "r.save(2)", "[exact: Repo"),
            Has("save", "o.save(4)", "[probable: Other"),
            Not("save", "o.save(4)", "[exact"),
        ],
    },
    Case {
        lang: "cpp-bare-free-function-called-inside-a-class",
        files: &[(
            "main.cpp",
            "void save(int n) {}\n\nclass W {\npublic:\n    void f() {\n        save(1);\n    }\n};\n",
        )],
        // Read as `this->save(1)`, but `W` has no `save`: the free function, for sure.
        checks: &[
            Has("save", "save(1)", "[exact"),
            Not("save", "save(1)", "[probable"),
        ],
    },
    Case {
        lang: "rust-bare-free-function-vs-method",
        files: &[(
            "src/main.rs",
            "use std::fs::File;\nmod util {\n    pub fn save(n: i32) {}\n}\npub struct Repo;\nimpl Repo {\n    pub fn save(&self, n: i32) {}\n    fn me(&self) {\n        (*self).save(6);\n    }\n}\nfn run(r: Repo, f: File) {\n    r.save(2);\n    util::save(3);\n    f.save(5);\n}\nfn main() {}\n",
        )],
        checks: &[
            Has("save", "util::save(3)", "[exact"),
            Has("save", "r.save(2)", "[exact: Repo"),
            Has("save", "f.save(5)", "[probable: File"),
            Not("save", "f.save(5)", "[exact"),
            // `*self` in `impl Repo` is a `Repo`.
            Has("save", "(*self).save(6)", "[exact: Repo"),
        ],
    },
    // The receiver rules (`resolve/rules.rs`) follow a re-export, an alias chain and a return
    // typed by a bound; what they add is `probable` at most.
    Case {
        lang: "rust-rules-reexport-alias-bound-return",
        files: &[
            (
                "src/main.rs",
                "mod inner;\nuse inner::Motor;\nuse inner::Motor as Car;\nuse inner::deep::{Engine, Mem, Store};\ntype E1 = Car;\ntype E2 = E1;\n\nstruct Holder<S: Store> {\n    store: S,\n}\nimpl<S: Store> Holder<S> {\n    fn get(&self) -> &S {\n        &self.store\n    }\n}\n\nfn make() -> E2 {\n    Engine::new()\n}\n\nfn main() {\n    let a: Motor = Engine::new();\n    a.start();\n    let b: E2 = make();\n    b.start();\n    let h = Holder { store: Mem };\n    h.get().flush();\n}\n",
            ),
            (
                "src/inner/mod.rs",
                "pub mod deep;\npub use deep::Engine as Motor;\n",
            ),
            (
                "src/inner/deep.rs",
                "pub struct Engine {\n    pub n: u32,\n}\nimpl Engine {\n    pub fn new() -> Self {\n        Engine { n: 0 }\n    }\n    pub fn start(&self) -> u32 {\n        self.n\n    }\n}\npub trait Store {\n    fn put(&mut self, k: u32);\n}\npub struct Mem;\nimpl Store for Mem {\n    fn put(&mut self, _k: u32) {}\n}\nimpl Mem {\n    pub fn flush(&self) -> usize {\n        0\n    }\n}\n",
            ),
        ],
        checks: &[
            // `deep` in `inner/mod.rs` is its child module: the renames reach `Engine`.
            Has("Engine.start", "a.start()", "[exact: Engine"),
            Has("Engine.start", "b.start()", "[exact: Engine"),
            Has("Mem.flush", "h.get().flush()", "[probable:"),
        ],
    },
    // The receiver rules in C++: a stack-declared value's chain of calls through a base class's
    // methods, whose names other types also define.
    Case {
        lang: "cpp-rules-return-chain-stack-decl",
        files: &[(
            "main.cpp",
            "class Unknown;\nclass Node {\npublic:\n    Node* First() { return 0; }\n    Node* Next() { return 0; }\n    virtual Unknown* ToUnknown() { return 0; }\n};\nclass Doc : public Node {};\nclass Handle {\npublic:\n    Handle First() { return *this; }\n    Handle Next() { return *this; }\n    Unknown* ToUnknown() { return 0; }\n};\nint use() {\n    Doc doc;\n    return doc.First()->Next()->ToUnknown() != 0;\n}\n",
        )],
        checks: &[Has(
            "Node.ToUnknown",
            "doc.First()->Next()->ToUnknown()",
            "exact: Node",
        )],
    },
    // A call on an overload set: `exact` when every overload returns the one type (const and
    // non-const pairs), `probable` for each type when they differ.
    Case {
        lang: "cpp-rules-call-on-an-overload-set",
        files: &[(
            "main.cpp",
            r#"struct A { void go(int) {} };
struct B { void go(int) {} };
struct Node {
    const A* first() const { return 0; }
    A* first() { return 0; }
    A* pick(const char*) { return 0; }
    B* pick(int) { return 0; }
    A* turn() { return 0; }
    B* turn() const { return 0; }
};
struct Sub : Node { B* first() { return 0; } };
void chained() { Node n; n.first()->go(1); }
void nested(Node* n) { n->first()->go(2); }
void by_argument(Node n) { n.pick(1)->go(3); }
void by_receiver(const Node& n) { n.turn()->go(4); }
void hidden(Sub s) { s.first()->go(5); }
"#,
        )],
        checks: &[
            Has("A.go", "go(1)", "exact: A"),
            Has("A.go", "go(2)", "exact: A"),
            Not("B.go", "go(1)", "B"),
            Not("B.go", "go(2)", "B"),
            Has("B.go", "go(3)", "probable: B"),
            Not("A.go", "go(3)", "exact"),
            Has("B.go", "go(4)", "probable: B"),
            Not("A.go", "go(4)", "exact"),
            Has("B.go", "go(5)", "exact: B"),
            Not("A.go", "go(5)", "A"),
        ],
    },
    // C++ twins in nested namespaces of one innermost name: `a::util` and `b::util` are two.
    Case {
        lang: "cpp-rules-nested-namespace-twins",
        files: &[
            (
                "a.h",
                "#pragma once\nnamespace a { namespace util {\nclass Client { public: void send(int n) {} };\n} }\n",
            ),
            (
                "b.h",
                "#pragma once\nnamespace b { namespace util {\nclass Client { public: void send(int n) {} };\n} }\n",
            ),
            (
                "main.cpp",
                "#include \"a.h\"\n#include \"b.h\"\nvoid run(b::util::Client& x) {\n    x.send(1);\n}\n",
            ),
        ],
        checks: &[
            Not("a.util.Client.send", "x.send(1)", ""),
            Has("b.util.Client.send", "x.send(1)", "exact"),
        ],
    },
    // Only an `#if`'s first branch counts its braces; a prefixed character literal's brace is
    // no brace: both namespace blocks close where they do.
    Case {
        lang: "cpp-rules-namespace-ends-past-else-branch-and-char-literal",
        files: &[
            (
                "billing.h",
                "#pragma once\nnamespace billing {\nclass Client { public: void send(int n) {} };\n}\n",
            ),
            (
                "shipping.h",
                "#pragma once\nnamespace shipping {\nclass Client { public: void send(int n) {} };\n}\n",
            ),
            (
                "c.cpp",
                "#include \"billing.h\"\n#include \"shipping.h\"\nnamespace shipping {\n#ifdef FAST\nvoid g() {\n#else\nvoid g(int) {\n#endif\n}\n}\nusing namespace billing;\nvoid f() { Client c; c.send(4); }\n",
            ),
            (
                "d.cpp",
                "#include \"billing.h\"\n#include \"shipping.h\"\nnamespace shipping {\nchar k = u8'}';\nint big = 1'000;\nvoid f() { Client c; c.send(5); }\n}\n",
            ),
        ],
        checks: &[
            Has("billing.Client.send", "c.send(4)", "exact"),
            Not("shipping.Client.send", "c.send(4)", ""),
            Has(
                "shipping.Client.send",
                "c.send(5)",
                "exact: shipping.Client",
            ),
        ],
    },
    // A smart pointer's or optional's own methods, called with `.`, are not the pointee's.
    Case {
        lang: "cpp-rules-smart-pointer-own-methods",
        files: &[(
            "m.cpp",
            "#include <memory>\n#include <optional>\nclass Repo { public: void reset() {} Repo* get() { return this; } bool has_value() { return true; } };\nvoid f(std::unique_ptr<Repo> up, std::shared_ptr<Repo> sp, std::optional<Repo> op) {\n    up.reset();\n    up->reset();\n    sp.get();\n    op.has_value();\n    auto u2 = std::make_unique<Repo>();\n    u2.reset();\n}\n",
        )],
        checks: &[
            Not("Repo.reset", "up.reset()", ""),
            Has("Repo.reset", "up->reset()", "exact: Repo"),
            Not("Repo.reset", "u2.reset()", ""),
            Not("Repo.get", "sp.get()", ""),
            Not("Repo.has_value", "op.has_value()", ""),
        ],
    },
    // The enclosing namespace's type hides the file's own type of another namespace and the
    // global one.
    Case {
        lang: "cpp-rules-enclosing-namespace-before-own-type",
        files: &[
            (
                "billing.h",
                "#pragma once\nnamespace billing {\nclass Client { public: void send(int n) {} };\n}\n",
            ),
            (
                "g.h",
                "#pragma once\nclass Client { public: void send(int n) {} };\n",
            ),
            (
                "main.cpp",
                "#include \"g.h\"\n#include \"billing.h\"\nnamespace billing { namespace detail {\nvoid f() {\n    Client c;\n    c.send(1);\n}\n} }\n",
            ),
            (
                "own.cpp",
                "#include \"billing.h\"\nnamespace shipping { class Client { public: void send(int n) {} }; }\nnamespace billing {\nvoid g() {\n    Client c;\n    c.send(2);\n}\n}\n",
            ),
        ],
        checks: &[
            Not("shipping.Client.send", "c.send(2)", ""),
            Has("billing.Client.send", "c.send(2)", "exact"),
            Not("global.Client.send", "c.send(1)", ""),
            Has("billing.Client.send", "c.send(1)", "exact"),
        ],
    },
    // An alias in a function body is meant there only; one in a namespace after a variable of
    // its name is still the namespace's.
    Case {
        lang: "cpp-rules-alias-in-a-function-body",
        files: &[
            (
                "t.hpp",
                "#pragma once\nclass Repo { public: void save(int n) {} };\nclass Other { public: void save(int n) {} };\n",
            ),
            (
                "n.cpp",
                "#include \"t.hpp\"\nvoid z() { using Store = Other; Store s; s.save(5); }\n",
            ),
            (
                "y.cpp",
                "#include \"t.hpp\"\nnamespace a {\nusing Store = Repo;\nvoid w() { Store s; s.save(6); }\n}\n",
            ),
            (
                "y2.cpp",
                "#include \"t.hpp\"\nvoid w2() { using Store = Repo; Store s; s.save(7); }\n",
            ),
        ],
        checks: &[
            Has("Repo.save", "s.save(6)", "exact"),
            Has("Repo.save", "s.save(7)", "exact"),
            Not("Repo.save", "s.save(5)", ""),
            Has("Other.save", "s.save(5)", "exact"),
            Not("Other.save", "s.save(6)", ""),
        ],
    },
    Case {
        lang: "cpp-rules-alias-after-a-variable-of-its-name",
        files: &[
            (
                "t.hpp",
                "#pragma once\nclass Repo { public: void save(int n) {} };\nclass Other { public: void save(int n) {} };\n",
            ),
            (
                "a.hpp",
                "#pragma once\n#include \"t.hpp\"\nnamespace x { int Store; }\nusing Store = Repo;\n",
            ),
            (
                "o.hpp",
                "#pragma once\n#include \"t.hpp\"\nnamespace y { using Store = Other; } // Repo save\n",
            ),
            (
                "m.cpp",
                "#include \"a.hpp\"\nvoid g(Store& s) { s.save(1); }\n",
            ),
            (
                "n.cpp",
                "#include \"o.hpp\"\nnamespace y { void h(Store& s) { s.save(2); } }\n",
            ),
        ],
        checks: &[
            Has("Repo.save", "s.save(1)", "exact"),
            Not("Repo.save", "s.save(2)", ""),
        ],
    },
    // `is_final` is a name, not the `final` specifier: a non-virtual method binds statically.
    Case {
        lang: "cpp-rules-underscored-name-is-no-virt-specifier",
        files: &[(
            "a.cpp",
            "class Base {\npublic:\n    void is_final(int n) {}\n};\nclass Mid : public Base {};\nclass Leaf : public Mid {\npublic:\n    void is_final(int n) {}\n};\nvoid use(Mid* m) {\n    m->is_final(2);\n}\n",
        )],
        checks: &[Has("Base.is_final", "m->is_final(2)", "exact: Mid")],
    },
    // A qualified call never dispatches: `Base::save(n)` is `Base`'s, no override's.
    Case {
        lang: "cpp-rules-qualified-call-does-not-dispatch",
        files: &[(
            "m.cpp",
            "class Base { public: virtual void save(int n) {} };\nclass Derived : public Base { public: void save(int n) override { Base::save(n); } };\n",
        )],
        checks: &[
            Not("Derived.save", "Base::save(n)", ""),
            Has("Base.save", "Base::save(n)", "exact"),
        ],
    },
    Case {
        lang: "cpp-rules-qualified-crtp-base-call",
        files: &[(
            "m.cpp",
            "template <typename D> class Base {\npublic:\n    void impl() {}\n};\nclass A : public Base<A> { public: void impl() {} };\nclass B : public Base<B> { public: void impl() {} };\nclass E : public A { public: void impl() { Base<A>::impl(); } };\n",
        )],
        checks: &[
            Not("B.impl", "Base<A>::impl()", ""),
            Has("Base.impl", "Base<A>::impl()", "exact"),
        ],
    },
    // Only a `static_cast<..>(this)` right before the call is a CRTP call, not an earlier cast.
    Case {
        lang: "cpp-rules-crtp-call-needs-the-cast",
        files: &[(
            "m.cpp",
            "struct Other { void impl() {} };\ntemplate <typename T> Other* foo(T* p) { return nullptr; }\ntemplate <typename D> class Base {\npublic:\n    int k(long x) { return static_cast<int>(x); }\n    void run() { foo<D>(this)->impl(); }\n};\nclass A : public Base<A> { public: void impl() {} };\n",
        )],
        checks: &[Not("A.impl", "foo<D>(this)->impl()", "exact")],
    },
    // A namespace's twin declared only in a file this one does not include hides nothing.
    Case {
        lang: "cpp-rules-enclosing-namespace-twin-of-an-unseen-file",
        files: &[
            (
                "main.cpp",
                "struct Impl { void go(int n) {} };\nnamespace a {\nvoid f() { Impl i; i.go(1); }\n}\n",
            ),
            (
                "other.cpp",
                "namespace a { struct Impl { void go(int n) {} }; void o() { Impl i; i.go(2); } }\n",
            ),
        ],
        checks: &[
            Has("global.Impl.go", "i.go(1)", "exact"),
            Not("a.Impl.go", "i.go(1)", ""),
            Has("a.Impl.go", "i.go(2)", "exact"),
        ],
    },
    // Each alias is the one declared where it is written, a class member's too.
    Case {
        lang: "cpp-rules-alias-is-its-own-declaration",
        files: &[
            (
                "t.h",
                "#pragma once\nstruct Repo { void save(int n) {} };\nstruct Store { void save(int n) {} };\n",
            ),
            (
                "m.cpp",
                "#include \"t.h\"\nvoid u0() { using T = Store; T t; t.save(1); }\nstruct Outer { using T = Repo; void in() { T t; t.save(2); } };\nvoid u1() { using T = Store; T t; t.save(3); }\n",
            ),
        ],
        checks: &[
            Has("Store.save", "t.save(1)", "exact"),
            Not("Repo.save", "t.save(1)", ""),
            Has("Repo.save", "t.save(2)", "exact"),
            Not("Store.save", "t.save(2)", ""),
            Has("Store.save", "t.save(3)", "exact"),
            Not("Repo.save", "t.save(3)", ""),
        ],
    },
    // A member alias is meant in its class and through it; an inner block's alias hides an
    // outer one.
    Case {
        lang: "cpp-rules-class-member-alias-and-inner-block-alias",
        files: &[
            (
                "t.h",
                "#pragma once\nstruct Repo { void save(int n) {} };\nstruct Store { void save(int n) {} };\n",
            ),
            (
                "m.cpp",
                "#include \"t.h\"\nstruct O {\n    using S = Store;\n    void m() { S s; s.save(1); }\n    void n() { using S = Repo; S s; s.save(2); }\n};\nvoid q() { O::S s; s.save(3); }\nvoid blk() {\n    using T = Store;\n    { using T = Repo; T t; t.save(4); }\n    T u; u.save(5);\n}\n",
            ),
        ],
        checks: &[
            Has("Store.save", "s.save(1)", "exact"),
            Not("Repo.save", "s.save(1)", ""),
            Has("Repo.save", "s.save(2)", "exact"),
            Not("Store.save", "s.save(2)", ""),
            Has("Store.save", "s.save(3)", "exact"),
            Not("Repo.save", "s.save(3)", ""),
            Has("Repo.save", "t.save(4)", "exact"),
            Not("Store.save", "t.save(4)", ""),
            Has("Store.save", "u.save(5)", "exact"),
            Not("Repo.save", "u.save(5)", ""),
        ],
    },
    // `util::Client` in `namespace a` is `a::util`'s; `::util::Client` the global `util`'s.
    Case {
        lang: "cpp-rules-qualified-name-from-the-enclosing-namespace",
        files: &[
            (
                "g.h",
                "#pragma once\nnamespace util { struct Client { void send(int n) {} }; }\n",
            ),
            (
                "a.h",
                "#pragma once\nnamespace a { namespace util { struct Client { void send(int n) {} }; } }\n",
            ),
            (
                "main.cpp",
                "#include \"g.h\"\n#include \"a.h\"\nnamespace a {\nvoid fa() { util::Client c; c.send(1); }\nvoid fb() { ::util::Client c; c.send(2); }\n}\nvoid g1() { util::Client c; c.send(3); }\n",
            ),
        ],
        checks: &[
            Has("a.h Client.send", "c.send(1)", "exact"),
            Not("g.h Client.send", "c.send(1)", ""),
            Has("g.h Client.send", "c.send(2)", "exact"),
            Not("a.h Client.send", "c.send(2)", ""),
            Has("g.h Client.send", "c.send(3)", "exact"),
            Not("a.h Client.send", "c.send(3)", ""),
        ],
    },
    // A `using namespace` and a namespace alias name the namespace from where they are written;
    // a directive's names join the namespace around both.
    Case {
        lang: "cpp-rules-using-namespace-and-namespace-alias-from-where-written",
        files: &[
            (
                "t.h",
                "#pragma once\nstruct Client { void send(int n) {} };\nnamespace a { namespace util { struct Client { void send(int n) {} }; } }\nnamespace b { namespace util { struct Client { void send(int n) {} }; } }\n",
            ),
            (
                "m.cpp",
                "#include \"t.h\"\nnamespace a { using namespace util; void f() { Client c; c.send(1); } }\nnamespace b { void g() { using namespace util; Client c; c.send(2); } }\nnamespace ab = a::util;\nvoid h() { ab::Client c; c.send(3); }\nnamespace b { void k() { util::Client c; c.send(4); } }\n",
            ),
        ],
        checks: &[
            Has("a.util.Client.send", "c.send(1)", "exact"),
            Not("global.Client.send", "c.send(1)", ""),
            Has("b.util.Client.send", "c.send(2)", "exact"),
            Not("global.Client.send", "c.send(2)", ""),
            Has("a.util.Client.send", "c.send(3)", "exact"),
            Has("b.util.Client.send", "c.send(4)", "exact"),
            Not("a.util.Client.send", "c.send(4)", ""),
        ],
    },
    // A class below `V` may inherit an override from another base: `v->f()` dispatches.
    Case {
        lang: "cpp-rules-override-in-a-sibling-base",
        files: &[(
            "m.cpp",
            "struct M1 { virtual void f(int n) {} };\nstruct V : virtual M1 {};\nstruct W : virtual M1 { void f(int n) override {} };\nstruct VW : V, W {};\nvoid c4(V* v) { v->f(1); }\nstruct P : M1 {};\nvoid c5(P* p) { p->f(2); }\n",
        )],
        checks: &[
            Has("M1.f", "v->f(1)", "hierarchy"),
            Not("M1.f", "v->f(1)", "exact"),
            Has("M1.f", "p->f(2)", "exact"),
        ],
    },
    // `d->Base::f()` runs `Base::f`; `F::sender()->send()` is no qualified call.
    Case {
        lang: "cpp-rules-qualified-member-call-and-qualified-receiver",
        files: &[(
            "m.cpp",
            "struct Base { virtual void f(int n) {} };\nstruct Derived : Base { void f(int n) override { this->Base::f(3); } };\nvoid q1(Derived* d) { d->Base::f(1); }\nvoid q2(Derived& d) { d.Derived::f(2); }\nstruct Q { virtual void send(int n) {} };\nstruct SQ : Q { void send(int n) override {} };\nstruct F { static Q* sender(); };\nvoid g() { F::sender()->send(4); }\n",
        )],
        checks: &[
            Has("Base.f", "d->Base::f(1)", "exact"),
            Not("Derived.f", "d->Base::f(1)", ""),
            Has("Derived.f", "d.Derived::f(2)", "exact"),
            Not("Base.f", "d.Derived::f(2)", ""),
            Has("Base.f", "this->Base::f(3)", "exact"),
            Not("Derived.f", "this->Base::f(3)", ""),
            Has(
                "Q.send",
                "sender()->send(4)",
                "probable: receiver of unknown type",
            ),
        ],
    },
    // A `\` before CRLF continues a preprocessor line; `typedef Repo* RP` aliases `Repo`.
    Case {
        lang: "cpp-rules-crlf-line-continuation-and-pointer-typedef",
        files: &[
            (
                "t.h",
                "#pragma once\nnamespace a { struct Client { void send(int n) {} }; }\nnamespace b { struct Client { void send(int n) {} }; }\nstruct Repo { void save(int n) {} };\nstruct Store { void save(int n) {} };\n",
            ),
            (
                "crlf.cpp",
                "#include \"t.h\"\r\nnamespace b {\r\n#define Y \\\r\n }\r\nvoid k() { Client c; c.send(1); }\r\n}\r\ntypedef Repo* RP;\r\nvoid p(RP r) { r->save(2); }\r\n",
            ),
        ],
        checks: &[
            Has("b.Client.send", "c.send(1)", "exact"),
            Not("a.Client.send", "c.send(1)", ""),
            Has("Repo.save", "r->save(2)", "exact"),
            Not("Store.save", "r->save(2)", ""),
        ],
    },
    Case {
        lang: "java-callback-param-of-functional-interface",
        files: &[
            (
                "Emitter.java",
                "import java.util.function.Consumer;\npublic interface Emitter {\n    void emit(String type, Consumer<Payload.PayloadBuilder> data);\n}\n",
            ),
            (
                "Payload.java",
                "public class Payload {\n    public static class PayloadBuilder {\n        public PayloadBuilder subject(String s) { return this; }\n    }\n}\n",
            ),
            (
                "Other.java",
                "public class Other {\n    Other subject(String s) { return this; }\n}\n",
            ),
            (
                "Use.java",
                "public class Use {\n    private final Emitter emitter;\n    private final Other other;\n    void go() {\n        emitter.emit(\"t\", builder -> builder.subject(\"x\"));\n        other.subject(\"y\");\n    }\n}\n",
            ),
        ],
        checks: &[
            Has(
                "PayloadBuilder.subject",
                "builder.subject(\"x\")",
                "exact: PayloadBuilder",
            ),
            Not("PayloadBuilder.subject", "other.subject(\"y\")", ""),
        ],
    },
    Case {
        lang: "java-lombok-superbuilder-and-nested-data",
        files: &[
            (
                "Base.java",
                "import lombok.*;\nimport lombok.experimental.SuperBuilder;\n@Data\n@SuperBuilder\npublic class Base {\n    private String name;\n}\n",
            ),
            (
                "Post.java",
                "import lombok.*;\nimport lombok.experimental.SuperBuilder;\n@Data\n@SuperBuilder\npublic class Post extends Base {\n    private String content;\n    @Data\n    public static class Spec {\n        private boolean publish;\n    }\n}\n",
            ),
            (
                "Other.java",
                "public class Other {\n    void setPublish(boolean b) {}\n    Other content(String s) { return this; }\n}\n",
            ),
            (
                "Use.java",
                "public class Use {\n    Post make(Post.Spec spec, Other o) {\n        spec.setPublish(true);\n        o.setPublish(false);\n        o.content(\"x\");\n        return Post.builder().name(\"n\").content(\"c\").build();\n    }\n}\n",
            ),
        ],
        checks: &[
            Has("Spec.setPublish", "spec.setPublish(true)", "exact: Spec"),
            Not("Spec.setPublish", "o.setPublish(false)", ""),
            Def("PostBuilder.content", "content(String content)"),
            Has("PostBuilder.content", ".content(\"c\")", "PostBuilder"),
            Not("PostBuilder.content", "o.content(\"x\")", ""),
            Has("BaseBuilder.name", ".name(\"n\")", "PostBuilder"),
            Has("PostBuilder.build", ".build()", "PostBuilder"),
            // A field query (and so `impact` on a changed field) reaches its builder setter.
            Has("Post.content", ".content(\"c\")", "PostBuilder"),
            Not("Post.content", "o.content(\"x\")", ""),
        ],
    },
    Case {
        lang: "java-lombok-record-ctor-builders-long-chain",
        files: &[
            (
                "Reason.java",
                "import lombok.Builder;\n@Builder\npublic record Reason(String a, String b, String c, String d, String e, String f, String commentName) {}\n",
            ),
            (
                "Ev.java",
                "import lombok.Builder;\npublic class Ev {\n    private final String client;\n    @Builder\n    Ev(String client) { this.client = client; }\n}\n",
            ),
            (
                "Other.java",
                "public class Other {\n    Other commentName(String s) { return this; }\n    Other client(String s) { return this; }\n    void build() {}\n}\n",
            ),
            (
                "Use.java",
                "public class Use {\n    void go(Other other) {\n        Reason.builder().a(\"1\").b(\"2\").c(\"3\").d(\"4\").e(\"5\").f(\"6\").commentName(\"c\").build();\n        Ev.builder().client(\"x\").build();\n        other.commentName(\"z\").client(\"y\").build();\n    }\n}\n",
            ),
        ],
        checks: &[
            Has(
                "ReasonBuilder.commentName",
                "commentName(\"c\")",
                "exact: ReasonBuilder",
            ),
            Not("ReasonBuilder.commentName", "other.commentName(\"z\")", ""),
            Has(
                "ReasonBuilder.build",
                "commentName(\"c\").build()",
                "exact: ReasonBuilder",
            ),
            Has("EvBuilder.client", "client(\"x\")", "exact: EvBuilder"),
            Not("EvBuilder.client", "client(\"y\")", ""),
        ],
    },
    Case {
        lang: "java-captured-locals-qualified-this-super",
        files: &[
            (
                "Adapter.java",
                "public abstract class Adapter<T> {\n    abstract void write(T v);\n    void flush() {}\n}\n",
            ),
            (
                "Other.java",
                "public class Other {\n    void write(Object v) {}\n    void helper() {}\n    void flush() {}\n}\n",
            ),
            (
                "Factory.java",
                "public class Factory {\n    Adapter<String> make(Adapter<String> delegate, Other other) {\n        return new Adapter<String>() {\n            @Override\n            void write(String v) {\n                delegate.write(v);\n                other.write(v);\n                Factory.this.helper();\n                super.flush();\n            }\n        };\n    }\n    void helper() {}\n}\n",
            ),
        ],
        checks: &[
            Has("Adapter.write", "delegate.write(v)", "Adapter"),
            Not("Adapter.write", "other.write(v)", ""),
            Has("Factory.helper", "Factory.this.helper()", "exact: Factory"),
            Not("Other.helper", "Factory.this.helper()", ""),
            Has("Adapter.flush", "super.flush()", "Adapter"),
            Not("Other.flush", "super.flush()", ""),
        ],
    },
    Case {
        lang: "java-unresolved-receiver-name-only-return",
        files: &[
            (
                "Two.java",
                "public class Two {\n    static class A { Item getItem() { return null; } Item getOnly() { return null; } }\n    static class B { Other getItem() { return null; } }\n}\nclass Item { void run() {} }\nclass Other { void run() {} }\n",
            ),
            (
                "Use.java",
                "public class Use {\n    void go() {\n        unknown().getItem().run();\n        unknown().getOnly().run();\n    }\n}\n",
            ),
        ],
        checks: &[
            Not("Item.run", "getItem().run()", "exact"),
            // Typed only by every loaded `getOnly()` agreeing: listed, but not as exact.
            Has("Item.run", "getOnly().run()", "probable: Item"),
        ],
    },
    Case {
        lang: "java-same-named-nested-type",
        files: &[
            (
                "Finder.java",
                "public class Finder {\n    static class Query { int page() { return 1; } }\n    int find(Query q) { return q.page(); }\n}\n",
            ),
            ("Query.java", "public class Query extends Base {}\n"),
            (
                "Base.java",
                "public class Base {\n    int page() { return 0; }\n}\n",
            ),
            (
                "Svc.java",
                "public class Svc {\n    int serve(Query q) { return q.page() + 1; }\n}\n",
            ),
        ],
        checks: &[
            Has("Query.page", "return q.page();", "exact: Finder.Query"),
            Not("Query.page", "q.page() + 1", ""),
        ],
    },
    Case {
        lang: "java-class-literal-generic-and-reactive-chains",
        files: &[
            (
                "Fetcher.java",
                "import java.util.Optional;\npublic class Fetcher {\n    <T> Optional<T> fetch(String key, Class<T> type) { return Optional.empty(); }\n}\n",
            ),
            (
                "Basic.java",
                "public class Basic {\n    String getLogo() { return \"\"; }\n}\n",
            ),
            (
                "Other.java",
                "public class Other {\n    String getLogo() { return \"\"; }\n}\n",
            ),
            (
                "Holder.java",
                "public class Holder {\n    Basic basic() { return null; }\n    public static class Inner { static Basic make() { return null; } }\n}\n",
            ),
            (
                "Use.java",
                "import java.util.List;\nimport java.util.concurrent.DelayQueue;\nimport org.slf4j.LoggerFactory;\npublic class Use {\n    DelayQueue<Basic> queue;\n    void go(Fetcher f, List<Holder> hs, boolean flag) throws Exception {\n        f.fetch(\"k\", Basic.class).filter(b -> b != null).map(b -> b.getLogo());\n        var x = f.fetch(\"k\", Basic.class).orElseThrow();\n        x.getLogo();\n        var n = flag ? new Basic() : null;\n        n.getLogo();\n        queue.take().getLogo();\n        hs.stream().map(Holder::basic).forEach(h -> h.getLogo());\n        Holder.Inner.make().getLogo();\n        LoggerFactory.getLogger(Other.class).getLogo();\n    }\n}\n",
            ),
        ],
        checks: &[
            Has("Basic.getLogo", "map(b -> b.getLogo())", "exact: Basic"),
            Has("Basic.getLogo", "x.getLogo()", "exact: Basic"),
            Has("Basic.getLogo", "n.getLogo()", "exact: Basic"),
            Has("Basic.getLogo", "queue.take().getLogo()", "exact: Basic"),
            Has("Basic.getLogo", "h.getLogo()", "exact: Basic"),
            Has(
                "Basic.getLogo",
                "Holder.Inner.make().getLogo()",
                "exact: Basic",
            ),
            Not("Other.getLogo", "getLogger(Other.class).getLogo()", ""),
            Not("Basic.getLogo", "getLogger(Other.class).getLogo()", ""),
        ],
    },
    // Czech names: the scan, the word edges and case folding must not stop at `ž` or `Č`.
    Case {
        lang: "csharp-czech-names",
        files: &[(
            "Sklad.cs",
            "namespace Demo {\n  public class Sklad {\n    public void Uložit(int číslo) { }\n    public int Číslo() { return 2; }\n  }\n  public class Klient {\n    public void Běh(Sklad s) {\n      s.Uložit(1);\n      var y = s.Číslo();\n    }\n  }\n}\n",
        )],
        checks: &[
            Def("Sklad.Uložit", "Uložit(int číslo)"),
            Has("Sklad.Uložit", "s.Uložit(1)", "Klient.Běh"),
            Has("Sklad.Číslo", "s.Číslo()", "Klient.Běh"),
        ],
    },
    Case {
        lang: "vb-czech-names-any-case",
        files: &[(
            "Sklad.vb",
            "Public Class SkladVb\n    Public Sub Uložit(ByVal číslo As Integer)\n    End Sub\n    Public Function Číslo() As Integer\n        Return 2\n    End Function\nEnd Class\n\nPublic Class KlientVb\n    Public Sub Běh(ByVal s As SkladVb)\n        s.ULOŽIT(1)\n        Dim y = s.číslo()\n    End Sub\nEnd Class\n",
        )],
        checks: &[
            Def("SkladVb.Uložit", "Sub Uložit(ByVal číslo As Integer)"),
            Has("SkladVb.Uložit", "s.ULOŽIT(1)", "KlientVb.Běh"),
            Has("SkladVb.ULOŽIT", "s.ULOŽIT(1)", "KlientVb.Běh"),
            Has("SkladVb.Číslo", "s.číslo()", "KlientVb.Běh"),
        ],
    },
    Case {
        lang: "pascal-czech-names-any-case",
        files: &[(
            "Sklad.pas",
            "unit Sklad;\n\ninterface\n\ntype\n  TSklad = class\n  public\n    procedure Uložit(číslo: Integer);\n    function Číslo: Integer;\n  end;\n\n  TKlient = class\n    procedure Beh(s: TSklad);\n  end;\n\nimplementation\n\nprocedure TSklad.Uložit(číslo: Integer);\nbegin\nend;\n\nfunction TSklad.Číslo: Integer;\nbegin\n  Result := 2;\nend;\n\nprocedure TKlient.Beh(s: TSklad);\nvar x: Integer;\nbegin\n  s.ULOŽIT(1);\n  x := s.číslo();\nend;\n\nend.\n",
        )],
        checks: &[
            Def("TSklad.Uložit", "procedure TSklad.Uložit(číslo: Integer)"),
            Has("TSklad.Uložit", "s.ULOŽIT(1)", "TKlient.Beh"),
            Has("TSklad.Číslo", "s.číslo()", "TKlient.Beh"),
        ],
    },
    Case {
        lang: "sql-czech-names-any-case",
        files: &[(
            "sklad.sql",
            "CREATE PROCEDURE dbo.Uložit @číslo INT AS\nBEGIN\n  SELECT 1;\nEND\nGO\nCREATE PROCEDURE dbo.Běh AS\nBEGIN\n  EXEC dbo.ULOŽIT 1;\nEND\nGO\n",
        )],
        checks: &[
            Def("dbo.Uložit", "CREATE PROCEDURE dbo.Uložit"),
            Has("dbo.Uložit", "EXEC dbo.ULOŽIT 1", "dbo.Běh"),
        ],
    },
    Case {
        lang: "java-python-ts-czech-names",
        files: &[
            (
                "java/Sklad.java",
                "package demo;\npublic class Sklad {\n  public void uložit(int číslo) { }\n  public int čtiČíslo() { return 2; }\n}\n",
            ),
            (
                "java/Klient.java",
                "package demo;\npublic class Klient {\n  void běh(Sklad s) {\n    s.uložit(1);\n    int y = s.čtiČíslo();\n  }\n}\n",
            ),
            (
                "py/sklad.py",
                "class SkladPy:\n    def uložit(self, číslo):\n        pass\n\n\ndef běh():\n    s = SkladPy()\n    s.uložit(1)\n",
            ),
            (
                "ts/sklad.ts",
                "export class SkladTs {\n  uložit(číslo: number): void {}\n}\n\nexport function běh(s: SkladTs) {\n  s.uložit(1);\n}\n",
            ),
        ],
        checks: &[
            Def("Sklad.uložit", "void uložit(int číslo)"),
            Has("Sklad.uložit", "s.uložit(1);", "Klient.běh"),
            Has("Sklad.čtiČíslo", "s.čtiČíslo()", "Klient.běh"),
            Def("SkladPy.uložit", "def uložit(self, číslo)"),
            Has("SkladPy.uložit", "s.uložit(1)", "běh"),
            Def("SkladTs.uložit", "uložit(číslo: number)"),
            Has("SkladTs.uložit", "s.uložit(1);", "běh"),
        ],
    },
    // Module-level constants reached through re-exports and globs.
    Case {
        lang: "ts-barrel-chain-constant",
        files: &[
            ("src/core/calc.ts", "export const RATE = 0.2;\n"),
            ("src/core/index.ts", "export * from './calc';\n"),
            ("src/lib/index.ts", "export * from '../core';\n"),
            ("src/barrel.ts", "export { RATE } from './lib';\n"),
            (
                "src/app/a.ts",
                "import { RATE } from '../lib';\nexport function price(x: number) { return x * RATE; }\n",
            ),
            (
                "src/app/b.ts",
                "import { RATE } from '../barrel';\nexport function bump(x: number) { return x + RATE; }\n",
            ),
            (
                "src/app/c.ts",
                "import * as lib from '../lib';\nexport function scale(x: number) { return lib.RATE * x; }\n",
            ),
            ("src/x.ts", "export * from './y';\n"),
            ("src/y.ts", "export * from './x';\n"),
            (
                "src/e.ts",
                "import { RATE } from './x';\nexport function looped() { return RATE - 1; }\n",
            ),
        ],
        checks: &[
            Has("src/core/calc.ts RATE", "x * RATE", "price"),
            Has("src/core/calc.ts RATE", "x + RATE", "bump"),
            Has("src/core/calc.ts RATE", "lib.RATE * x", "scale"),
            Not("src/core/calc.ts RATE", "RATE - 1", ""),
        ],
    },
    Case {
        lang: "commonjs-require-constant",
        files: &[
            (
                "calc.js",
                "const RATE = 0.2;\nexports.LIMIT = 5;\nmodule.exports = { RATE };\n",
            ),
            (
                "f.js",
                "const { RATE } = require('./calc');\nfunction f(x) { return x * RATE; }\nmodule.exports = { f };\n",
            ),
            (
                "g.js",
                "const c = require('./calc');\nfunction g(x) { return x * c.RATE; }\nmodule.exports = { g };\n",
            ),
            (
                "h.js",
                "const { RATE: R } = require('./calc');\nfunction h(x) { return x - R; }\nmodule.exports = { h };\n",
            ),
        ],
        checks: &[
            Has("calc.js RATE", "x * RATE", "`f`"),
            Has("calc.js RATE", "x * c.RATE", "`g`"),
            Has("calc.js RATE", "x - R", "`h`"),
            Not("calc.js RATE", "require(", ""),
            Def("LIMIT", "exports.LIMIT = 5"),
        ],
    },
    Case {
        lang: "rust-pub-use-and-glob-constant",
        files: &[
            (
                "src/lib.rs",
                "mod limits;\nmod user;\nmod glob;\nmod own;\npub use limits::CAP;\n",
            ),
            ("src/limits.rs", "pub const CAP: usize = 8;\n"),
            (
                "src/user.rs",
                "use crate::CAP;\npub fn u() -> usize { CAP + 1 }\n",
            ),
            (
                "src/glob.rs",
                "use crate::limits::*;\npub fn g() -> usize { CAP * 2 }\n",
            ),
            (
                "src/own.rs",
                "use crate::limits::*;\nconst CAP: usize = 1;\npub fn o() -> usize { CAP - 1 }\n",
            ),
        ],
        checks: &[
            Has("src/limits.rs CAP", "CAP + 1", "`u`"),
            Has("src/limits.rs CAP", "CAP * 2", "`g`"),
            Not("src/limits.rs CAP", "CAP - 1", ""),
        ],
    },
    Case {
        lang: "python-package-reexport-glob-and-guarded-constants",
        files: &[
            (
                "pkg/conf.py",
                "from typing import TYPE_CHECKING\nMAX_RETRY = 3\nif TYPE_CHECKING:\n    TIMEOUT = 5\ntry:\n    import fastjson\n    FAST = True\nexcept ImportError:\n    FAST = False\n",
            ),
            ("pkg/__init__.py", "from .conf import MAX_RETRY\n"),
            (
                "app/a.py",
                "from pkg import MAX_RETRY\n\n\ndef a():\n    return MAX_RETRY + 1\n",
            ),
            (
                "app/b.py",
                "from pkg.conf import *\n\n\ndef b():\n    return MAX_RETRY * 2\n",
            ),
            (
                "app/c.py",
                "from pkg.conf import FAST, TIMEOUT\n\n\ndef c():\n    return FAST or TIMEOUT\n",
            ),
        ],
        checks: &[
            Has("pkg/conf.py MAX_RETRY", "MAX_RETRY + 1", "`a`"),
            Has("pkg/conf.py MAX_RETRY", "MAX_RETRY * 2", "`b`"),
            Def("TIMEOUT", "TIMEOUT = 5"),
            Has("TIMEOUT", "FAST or TIMEOUT", "`c`"),
            Def("FAST", "FAST = True"),
            Has("FAST", "FAST = False", "write"),
        ],
    },
    Case {
        lang: "protobuf-messages-enums-services",
        files: &[(
            "s.proto",
            "syntax = \"proto3\";\nmessage Order { int64 id = 1; repeated Item items = 2; }\nmessage Item { string sku = 1; }\nenum Status { UNKNOWN = 0; PAID = 1; }\nservice OrderService { rpc GetOrder (Item) returns (Order); }\n",
        )],
        checks: &[
            Def("Order.items", "message Order"),
            Def("Status.PAID", "enum Status"),
            Def("OrderService.GetOrder", "rpc GetOrder"),
        ],
    },
    Case {
        lang: "sql-embedded-multiline-raw-and-kotlin-strings",
        files: &[
            ("schema.sql", "CREATE TABLE accounts (id int);\n"),
            (
                "a.go",
                "package main\nfunc load(db *DB) {\n    db.Query(`\nSELECT id\nFROM accounts\nWHERE id = $1`, 5)\n    log(\"Delete from cache\")\n}\n",
            ),
            (
                "k.kt",
                "class R { fun f() = jdbc.query(\"\"\"SELECT id FROM accounts WHERE x = 1\"\"\") }\n",
            ),
            (
                "r.rs",
                "fn f() { sqlx::query(r#\"SELECT id FROM accounts WHERE x = 1\"#); }\n",
            ),
            (
                "p.py",
                "def f(c):\n    c.execute(\"SELECT id \" + \"FROM accounts WHERE x = 1\")\n",
            ),
            (
                "o.proto",
                "message Outer { oneof choice { string name = 2; } }\n",
            ),
        ],
        checks: &[
            Has("accounts", "FROM accounts", "exact"),
            Has("accounts", "jdbc.query", "exact"),
            Has("accounts", "sqlx::query", "exact"),
            Has("accounts", "FROM accounts WHERE x = 1\")", "exact"),
            Not("cache", "from cache", "exact"),
            Def("Outer.name", "message Outer"),
        ],
    },
    Case {
        lang: "sql-embedded-in-host-language-strings",
        files: &[
            (
                "schema.sql",
                "CREATE TABLE orders (id int, total int);\nCREATE TABLE customers (id int);\n",
            ),
            ("Order.java", "public class Order {}\n"),
            (
                "Repo.java",
                "public class Repo {\n    void load(JdbcTemplate jdbc, long id) {\n        jdbc.query(\"SELECT c.id FROM customers c \" +\n            \"JOIN orders o ON o.cid = c.id WHERE c.id = \" + id, m);\n        jdbc.update(\"UPDATE orders SET total = :total WHERE id = :id\");\n        jdbc.update(\"DELETE FROM orders WHERE id = ${id}\");\n        String s = \"Select an option from the list\";\n    }\n    @Query(\"select o from Order o where o.id = :id\")\n    Order find(long id);\n}\n",
            ),
            (
                "a.py",
                "def load(cur):\n    cur.execute(\"INSERT INTO orders (id) \"\n                \"VALUES (%s)\", (1,))\n",
            ),
            (
                "a.go",
                "package main\nfunc load(db *DB) {\n    db.Query(`SELECT id FROM customers WHERE total > $1`, 5)\n}\n",
            ),
        ],
        checks: &[
            Has("customers", "FROM customers c", "exact"),
            Has("orders", "JOIN orders o", "exact"),
            Has("orders", "UPDATE orders SET", "exact"),
            Has("orders", "DELETE FROM orders", "exact"),
            Has("orders", "INSERT INTO orders", "exact"),
            Has("customers", "SELECT id FROM customers", "exact"),
            Has("Order", "select o from Order o", "exact"),
            Not("list", "from the list", "exact"),
            Not("cache", "from cache", "exact"),
        ],
    },
    Case {
        lang: "markdown-headings-do-not-hide-code-fields",
        files: &[
            (
                "Config.java",
                "class Config {\n    private int maxRetries;\n    int get() { return this.maxRetries; }\n}\n",
            ),
            ("README.md", "# C#\n\n## maxRetries\n"),
        ],
        checks: &[Def("maxRetries", "private int maxRetries")],
    },
    Case {
        lang: "cpp-outline-macros-namespaces-unions-enumerators-aliases",
        files: &[(
            "a.cpp",
            "#define SQUARE(x) ((x)*(x))\nnamespace ns { int nsv = 1; }\nenum class E { A, B };\nunion U { int a; float b; };\nusing Alias = int;\ntemplate <typename T> concept Num = true;\ntypedef struct Pt { int x; } Pt_t;\n",
        )],
        checks: &[
            Def("SQUARE", "#define SQUARE"),
            Def("ns", "namespace ns"),
            Def("nsv", "int nsv"),
            Def("E.A", "enum class E"),
            Def("U", "type U"),
            Def("Alias", "using Alias"),
            Def("Num", "concept Num"),
            Def("Pt_t", "Pt_t"),
        ],
    },
    Case {
        lang: "c-outline-enumerators-and-typedef-names",
        files: &[(
            "a.c",
            "enum Mode { M1, M2 };\nstruct S { int a; };\ntypedef struct S S_t;\n#define MAX(a,b) ((a)>(b)?(a):(b))\n",
        )],
        checks: &[
            Def("Mode.M1", "enum Mode"),
            Def("S_t", "typedef struct S S_t"),
            Def("MAX", "#define MAX"),
        ],
    },
    Case {
        lang: "typescript-outline-namespaces",
        files: &[(
            "a.ts",
            "namespace NS { export function nf() {} }\ndeclare module \"ext\" { export function dm(): void; }\n",
        )],
        checks: &[Def("NS", "namespace NS"), Def("dm", "function dm")],
    },
    Case {
        lang: "python-untyped-class-attribute",
        files: &[("a.py", "class K:\n    CONST = 2\n    attr: int = 1\n")],
        checks: &[Def("K.CONST", "CONST = 2"), Def("K.attr", "attr: int = 1")],
    },
    Case {
        lang: "bash-functions-calls-and-variables",
        files: &[(
            "r.sh",
            "#!/bin/bash\nVERSION=1\nexport API_URL=http://x\ndeploy() {\n  build \"$1\"\n}\nbuild() { echo hi; }\ndeploy staging\n",
        )],
        checks: &[
            Def("deploy", "deploy()"),
            Def("VERSION", "VERSION=1"),
            Def("API_URL", "API_URL=http://x"),
            Has("build", "build \"$1\"", "exact: direct call"),
            Not("echo", "echo hi", "direct call"),
        ],
    },
    Case {
        lang: "markdown-headings-are-defs",
        files: &[(
            "README.md",
            "# C#\n\n## Installation\n\ntext\n\nUsage\n-----\n",
        )],
        checks: &[
            Def("README.md", "## Installation"),
            Def("README.md", "# C#"),
            Def("README.md", "Usage"),
        ],
    },
    Case {
        lang: "rust-outline-macros-variants-mods-assoc-items",
        files: &[(
            "lib.rs",
            "macro_rules! my_mac { () => {}; }\npub enum Color { Red, Green(u8) }\nunion Uni { a: u8 }\npub mod inner {\n    pub const NESTED: u32 = 1;\n}\npub trait Tr { type Assoc; const CC: u8; }\n",
        )],
        checks: &[
            Def("my_mac", "macro_rules! my_mac"),
            Def("Color.Red", "pub enum Color"),
            Def("Uni", "type Uni"),
            Def("inner", "pub mod inner"),
            Def("NESTED", "pub const NESTED"),
            Def("Tr.Assoc", "pub trait Tr"),
            Def("CC", "const CC"),
        ],
    },
    Case {
        lang: "go-test-functions-listed-as-tests",
        files: &[
            (
                "a.go",
                "package main\nfunc helper(n int) {}\nfunc run() { helper(2) }\n",
            ),
            (
                "a_test.go",
                "package main\nimport \"testing\"\nfunc TestX(t *testing.T) { helper(1) }\n",
            ),
        ],
        checks: &[InTests("helper", "helper(1)")],
    },
    Case {
        lang: "python-test-functions-listed-as-tests",
        files: &[
            (
                "a.py",
                "def helper(n):\n    pass\ndef run():\n    helper(2)\n",
            ),
            (
                "test_a.py",
                "from a import helper\ndef test_x():\n    helper(1)\n",
            ),
        ],
        checks: &[InTests("helper", "helper(1)")],
    },
    Case {
        lang: "java-try-with-resources-without-the-word-close",
        files: &[(
            "ErrorController.java",
            "import io.opentelemetry.context.Scope;\npublic class ErrorController {\n    private void logError() {\n        try (Scope parentScope = parentContext.makeCurrent()) {\n            try (Scope errorScope = span.makeCurrent()) { work(); }\n        }\n    }\n}\n",
        )],
        checks: &[
            Has("Scope.close", "try (Scope parentScope", "exact: Scope"),
            Has("Scope.close", "try (Scope errorScope", "exact: Scope"),
        ],
    },
    Case {
        lang: "prod-report-3-enums-nested-builder-close-alter-bare-file",
        files: &[
            (
                "ErrorResponse.java",
                "public class ErrorResponse {\n    public enum ErrorCode { BAD_REQUEST_DATA, TOO_MANY_ATTEMPTS }\n}\n",
            ),
            (
                "Use.java",
                "class Use {\n    void go(SearchProvider provider) {\n        builder.code(ErrorResponse.ErrorCode.TOO_MANY_ATTEMPTS);\n        boolean on = switch (provider) {\n            case NONE -> false;\n            case LUCENE -> true;\n        };\n        try (Scope parentScope = ctx.makeCurrent()) { work(); }\n    }\n}\nenum SearchProvider { NONE, LUCENE }\nclass Scope implements AutoCloseable { public void close() {} }\n",
            ),
            (
                "Status.java",
                "import lombok.Builder;\nenum StatusA { OK; public static class Converter extends BaseConverter<StatusA> {} }\nenum StatusB { ERR; public static class Converter extends BaseConverter<StatusB> {} }\nclass BaseConverter<T> { }\n@Builder\nclass Domain { private String name; }\n",
            ),
            (
                "db/m.sql",
                "ALTER TABLE my_table\n    ADD custom_name nvarchar(255) NULL;\n",
            ),
            (
                "tsconfig.json",
                "{\"compilerOptions\": {\"paths\": {\"@dto/*\": [\"src/dto/*\"]}}}",
            ),
            (
                ".gitlab-ci.yml",
                ".clone_frontend: &clone_frontend\n  - git clone x\n",
            ),
            ("pkg/client.py", "def connect():\n    pass\n"),
        ],
        checks: &[
            Has(
                "ErrorResponse.ErrorCode.TOO_MANY_ATTEMPTS",
                "ErrorResponse.ErrorCode.TOO_MANY_ATTEMPTS",
                "access: ErrorCode",
            ),
            Has("LUCENE", "case LUCENE", "access: SearchProvider"),
            Def("StatusA.Converter", "type Converter"),
            Def("Domain.DomainBuilder", "Domain build()"),
            Has("Scope.close", "try (Scope parentScope", "exact: Scope"),
            Def("db/m.sql", "ADD custom_name"),
            Def("@dto/*", "\"@dto/*\""),
            Def("client.py", "def connect()"),
        ],
    },
    Case {
        lang: "config-dotfiles-outline-depth-and-scoped-keys",
        files: &[
            (
                ".gitlab-ci.yml",
                "run_e2e_test:\n  stage: build\n.clone_frontend:\n  script: [y]\nbuild_e2e_test:\n  extends: .clone_frontend\n",
            ),
            (
                ".github/workflows/ci.yml",
                "jobs:\n  deploy:\n    runs-on: ubuntu\n",
            ),
            (
                "osp-ng/package.json",
                "{\n  \"scripts\": {\n    \"test-ci\": \"ng test\"\n  },\n  \"dependencies\": { \"@angular/core\": \"^18\" }\n}\n",
            ),
            (
                "pom.xml",
                "<project>\n <properties><a.b>1</a.b></properties>\n <dependencies><dependency><groupId>g</groupId></dependency></dependencies>\n</project>\n",
            ),
        ],
        checks: &[
            Def("run_e2e_test", "run_e2e_test:"),
            Def(".gitlab-ci.yml run_e2e_test", "run_e2e_test:"),
            Def(".gitlab-ci.yml .clone_frontend", ".clone_frontend:"),
            Def(".clone_frontend", ".clone_frontend:"),
            Has(
                ".clone_frontend",
                "extends: .clone_frontend",
                "config reference",
            ),
            Def("jobs.deploy", "deploy:"),
            Def("scripts.test-ci", "\"test-ci\""),
            Def("dependencies.@angular/core", "@angular/core"),
            Def("pom.xml", "<dependencies>"),
            Def("pom.xml", "<properties>"),
        ],
    },
    Case {
        lang: "config-flow-inline-quoted-and-placeholders",
        files: &[
            (
                "flow.yml",
                "flow: {alpha: 1, beta: {gamma: 2}}\nurl: http://${server.host}:${server.port:8080}/x\nserver:\n  port: 1\n  host: h\n",
            ),
            (
                "inline.toml",
                "inline = { k = 1, n = { z = 2 } }\n\"quoted.dot\" = 1\na.\"b.c\".d = 2\n",
            ),
        ],
        checks: &[
            Def("beta.gamma", "gamma: 2"),
            Def("inline.n.z", "z = 2"),
            Def("a.b.c.d", "d = 2"),
            Def("server.port", "port: 1"),
            Has("server.port", "${server.port:8080}", "config reference"),
            Has("server.host", "${server.host}", "config reference"),
        ],
    },
    Case {
        lang: "config-formats-yaml-properties-json-toml-xml",
        files: &[
            (
                "application.yml",
                "server:\n  port: 8080\nbuild-app:\n  stage: build\ntest-app:\n  needs: [build-app]\n",
            ),
            (
                "application.properties",
                "server.port=8080\nspring.application.name=x\n",
            ),
            (
                "package.json",
                "{\"name\":\"x\",\"scripts\":{\"build\":\"ng build\"}}",
            ),
            (
                "Cargo.toml",
                "[package]\nname = \"x\"\n[dependencies.serde]\nversion = \"1\"\n",
            ),
            (
                "UserMapper.xml",
                "<mapper namespace=\"com.x.UserMapper\">\n  <select id=\"selectById\" resultType=\"com.x.User\">select 1</select>\n</mapper>\n",
            ),
            (
                "src/UserMapper.java",
                "public interface UserMapper { User selectById(long id); }\nclass User { }\n",
            ),
            (
                "src/A.java",
                "class A { @Value(\"${server.port}\") int p; }\n",
            ),
        ],
        checks: &[
            Def("application.yml", "port: 8080"),
            Def("server.port", "[server] `port: 8080`"),
            Def("server.port", "server.port=8080"),
            Has("server.port", "@Value", "literal match"),
            Def("build-app", "build-app:"),
            Has("build-app", "needs: [build-app]", "config reference"),
            Def("scripts.build", "ng build"),
            Def("dependencies.serde.version", "version = \"1\""),
            Def("UserMapper.selectById", "User selectById(long id)"),
            Def("UserMapper.selectById", "<select id=\"selectById\""),
        ],
    },
    Case {
        lang: "java-varargs-subtype-and-unknown-argument",
        files: &[(
            "BaseTest.java",
            "public class BaseTest {\n    protected User mockAuth(GrantedAuthority... authorities) { return null; }\n    void use(SimpleGrantedAuthority role, ExternalAuthority ext, String text) {\n        mockAuth(role);\n        mockAuth(ext);\n        mockAuth(text);\n    }\n}\nclass User { }\ninterface GrantedAuthority { }\nclass SimpleGrantedAuthority implements GrantedAuthority { }\n",
        )],
        checks: &[
            Has(
                "BaseTest.mockAuth(GrantedAuthority...)",
                "mockAuth(role)",
                "exact: BaseTest",
            ),
            Has(
                "BaseTest.mockAuth(GrantedAuthority...)",
                "mockAuth(ext)",
                "probable: BaseTest",
            ),
            Not(
                "BaseTest.mockAuth(GrantedAuthority...)",
                "mockAuth(text)",
                "BaseTest",
            ),
        ],
    },
    Case {
        lang: "multi-term-with-non-symbol-word-and-file-queries",
        files: &[
            ("src/MyEnum.java", "public enum MyEnum { A, B }\n"),
            ("src/Use.java", "class Use { MyEnum m = MyEnum.B; }\n"),
            ("application.properties", "server.port=8080\n"),
            (
                "cmd/app/entrypoint.go",
                "package app\ntype ProcessManager struct{}\nfunc (p *ProcessManager) Run() { p.shutdown() }\nfunc (p *ProcessManager) shutdown() {}\nfunc main() { pm := &ProcessManager{}; pm.Run() }\n",
            ),
        ],
        checks: &[
            Def("MyEnum enum", "type MyEnum"),
            Has("MyEnum enum", "MyEnum m = MyEnum.B", "field"),
            Def(
                "cmd/app/entrypoint.go ProcessManager.Run ProcessManager.shutdown",
                "shutdown()",
            ),
            Has(
                "cmd/app/entrypoint.go ProcessManager.Run ProcessManager.shutdown",
                "pm.Run()",
                "exact: ProcessManager",
            ),
        ],
    },
    Case {
        lang: "js-helper-named-test-is-not-a-test-block",
        files: &[(
            "t.js",
            "describe('suite', () => {\n    it('t0', () => { test(app); r.end(function (e) {}); });\n    it('t1', () => { test(app); r.end(function (e) {}); });\n    it('t2', () => { test(app); r.end(function (e) {}); });\n    it('t3', () => { test(app); r.end(function (e) {}); });\n    it('t4', () => { test(app); r.end(function (e) {}); });\n    it('t5', () => { test(app); r.end(function (e) {}); });\n    it('t6', () => { test(app); r.end(function (e) {}); });\n    it('t7', () => { test(app); r.end(function (e) {}); });\n    it('t8', () => { test(app); r.end(function (e) {}); });\n    it('t9', () => { test(app); r.end(function (e) {}); });\n    it('t10', () => { test(app); r.end(function (e) {}); });\n    it('t11', () => { test(app); r.end(function (e) {}); });\n    it('t12', () => { test(app); r.end(function (e) {}); });\n    it('t13', () => { test(app); r.end(function (e) {}); });\n    it('t14', () => { test(app); r.end(function (e) {}); });\n    it('t15', () => { test(app); r.end(function (e) {}); });\n    it('t16', () => { test(app); r.end(function (e) {}); });\n    it('t17', () => { test(app); r.end(function (e) {}); });\n    it('t18', () => { test(app); r.end(function (e) {}); });\n    it('t19', () => { test(app); r.end(function (e) {}); });\n    it('t20', () => { test(app); r.end(function (e) {}); });\n    it('t21', () => { test(app); r.end(function (e) {}); });\n    it('t22', () => { test(app); r.end(function (e) {}); });\n    it('t23', () => { test(app); r.end(function (e) {}); });\n    it('t24', () => { test(app); r.end(function (e) {}); });\n    it('t25', () => { test(app); r.end(function (e) {}); });\n    it('t26', () => { test(app); r.end(function (e) {}); });\n    it('t27', () => { test(app); r.end(function (e) {}); });\n    it('t28', () => { test(app); r.end(function (e) {}); });\n    it('t29', () => { test(app); r.end(function (e) {}); });\n    it('t30', () => { test(app); r.end(function (e) {}); });\n    it('t31', () => { test(app); r.end(function (e) {}); });\n    it('t32', () => { test(app); r.end(function (e) {}); });\n    it('t33', () => { test(app); r.end(function (e) {}); });\n    it('t34', () => { test(app); r.end(function (e) {}); });\n    it('t35', () => { test(app); r.end(function (e) {}); });\n    it('t36', () => { test(app); r.end(function (e) {}); });\n    it('t37', () => { test(app); r.end(function (e) {}); });\n    it('t38', () => { test(app); r.end(function (e) {}); });\n    it('t39', () => { test(app); r.end(function (e) {}); });\n    it('t40', () => { test(app); r.end(function (e) {}); });\n    it('t41', () => { test(app); r.end(function (e) {}); });\n    it('t42', () => { test(app); r.end(function (e) {}); });\n    it('t43', () => { test(app); r.end(function (e) {}); });\n    it('t44', () => { test(app); r.end(function (e) {}); });\n    it('t45', () => { test(app); r.end(function (e) {}); });\n    it('t46', () => { test(app); r.end(function (e) {}); });\n    it('t47', () => { test(app); r.end(function (e) {}); });\n    it('t48', () => { test(app); r.end(function (e) {}); });\n    it('t49', () => { test(app); r.end(function (e) {}); });\n    it('t50', () => { test(app); r.end(function (e) {}); });\n    it('t51', () => { test(app); r.end(function (e) {}); });\n    it('t52', () => { test(app); r.end(function (e) {}); });\n    it('t53', () => { test(app); r.end(function (e) {}); });\n    it('t54', () => { test(app); r.end(function (e) {}); });\n    it('t55', () => { test(app); r.end(function (e) {}); });\n    it('t56', () => { test(app); r.end(function (e) {}); });\n    it('t57', () => { test(app); r.end(function (e) {}); });\n    it('t58', () => { test(app); r.end(function (e) {}); });\n    it('t59', () => { test(app); r.end(function (e) {}); });\n});\nfunction test(app) {}\n",
        )],
        checks: &[Def("test", "function test(app)")],
    },
    Case {
        lang: "prod-report-2-java-varargs-anon-constants-slf4j",
        files: &[
            (
                "BaseTest.java",
                "public class BaseTest {\n    protected User mockAuth(GrantedAuthority... authorities) { return null; }\n    protected User mockAuth(Integer id, GrantedAuthority... authorities) { return null; }\n    void use(GrantedAuthority roleA, GrantedAuthority roleB) {\n        mockAuth();\n        mockAuth(roleA, roleB);\n        mockAuth(roleA);\n    }\n}\nclass User { }\nclass GrantedAuthority { }\n",
            ),
            (
                "Anon.java",
                "interface SpanExporter { int flush(); }\nclass MyControllerTest {\n    void testA() {\n        var exporter = new SpanExporter() {\n            @Override public int flush() { return 2; }\n        };\n        exporter.flush();\n    }\n}\n",
            ),
            (
                "Res.java",
                "import lombok.extern.slf4j.Slf4j;\n@Slf4j\npublic class MyResolver { public void resolve() { log.warn(\"x\"); } }\n",
            ),
            (
                "Attrs.java",
                "public final class Attrs {\n    public static final String EFFECTIVE_TENANT_ATTR = \"t\";\n    public static final String TRACE_CONTEXT_ATTRIBUTE = \"c\";\n}\n",
            ),
            (
                "UseAttrs.java",
                "import static Attrs.EFFECTIVE_TENANT_ATTR;\npublic class UseAttrs {\n    void go(Req request) {\n        request.getAttribute(EFFECTIVE_TENANT_ATTR);\n        request.setAttribute(Attrs.TRACE_CONTEXT_ATTRIBUTE, \"x\");\n    }\n}\nclass Req { void setAttribute(String a, Object o) {} Object getAttribute(String a) { return null; } }\n",
            ),
        ],
        checks: &[
            Has(
                "BaseTest.mockAuth(GrantedAuthority...)",
                "mockAuth();",
                "exact: BaseTest",
            ),
            Has(
                "BaseTest.mockAuth(GrantedAuthority...)",
                "mockAuth(roleA, roleB)",
                "exact: BaseTest",
            ),
            Has(
                "BaseTest.mockAuth(GrantedAuthority...)",
                "mockAuth(roleA);",
                "exact: BaseTest",
            ),
            Def("SpanExporter.flush", "int flush()"),
            Def("SpanExporter.flush", "MyControllerTest$1"),
            Has(
                "SpanExporter.flush",
                "exporter.flush()",
                "exact: SpanExporter",
            ),
            Def("MyResolver.log", "Logger log"),
            Def("EFFECTIVE_TENANT_ATTR", "EFFECTIVE_TENANT_ATTR = \"t\""),
            Has(
                "EFFECTIVE_TENANT_ATTR",
                "request.getAttribute(EFFECTIVE_TENANT_ATTR)",
                "access: Attrs",
            ),
            Has(
                "TRACE_CONTEXT_ATTRIBUTE",
                "Attrs.TRACE_CONTEXT_ATTRIBUTE",
                "access: Attrs",
            ),
        ],
    },
    Case {
        lang: "prod-report-2-sql-and-angular-template-variables",
        files: &[
            (
                "m.sql",
                "CREATE TABLE tenant (id INT PRIMARY KEY);\nCREATE TABLE domain (id INT PRIMARY KEY, tenant_id INT REFERENCES tenant(id));\n",
            ),
            (
                "tpl.html",
                "<div *ngIf=\"items$ | async as itemsList; else loading\">\n  <span>{{ itemsList.length }}</span>\n</div>\n",
            ),
        ],
        checks: &[
            Def("m.sql", "type domain -> tenant"),
            Def("itemsList", "template variable `itemsList`"),
            Has("itemsList", "itemsList.length", "direct call"),
        ],
    },
    Case {
        lang: "prod-report-annotations-fields-attributes-nested-it",
        files: &[
            ("Ann.java", "public @interface TransactionalWrite { }\n"),
            (
                "Ctl.java",
                "import org.springframework.security.access.prepost.PreAuthorize;\npublic class Ctl {\n    @PreAuthorize(\"hasRole('A')\")\n    public String a() { return \"\"; }\n    @TransactionalWrite\n    public void b() { }\n}\n",
            ),
            (
                "page.ts",
                "export class FormPage {\n  vlastniNazevValue: string;\n  init() { this.vlastniNazevValue = 'x'; }\n}\nexport class Svc { run() {} }\n",
            ),
            (
                "page.html",
                "<button data-test=\"odeslat\">{{ vlastniNazevValue }}</button>\n<button data-test=\"login-button\">x</button>\n",
            ),
            (
                "flow.cy.ts",
                "import { Svc } from './page';\ndescribe('flow', () => {\n  let svc: Svc;\n  it('runs', () => { svc.run(); });\n  it('uses selector', () => { cy.get('[data-test=\"odeslat\"]'); });\n});\n",
            ),
        ],
        checks: &[
            Has("PreAuthorize", "@PreAuthorize", "exact: annotation"),
            Has(
                "TransactionalWrite",
                "@TransactionalWrite",
                "exact: annotation",
            ),
            Def("vlastniNazevValue", "vlastniNazevValue: string;"),
            Has(
                "vlastniNazevValue",
                "this.vlastniNazevValue = 'x'",
                "access: FormPage",
            ),
            Has(
                "data-test=\"odeslat\"",
                "data-test=\"odeslat\"",
                "literal match",
            ),
            Has(
                "[data-test=\"odeslat\"]",
                "cy.get('[data-test=",
                "literal match",
            ),
            Not("data-test=\"odeslat\"", "login-button", "literal match"),
            Def("flow.cy.ts", "it('runs'"),
            Has("Svc.run", "svc.run()", "exact: Svc"),
        ],
    },
    Case {
        lang: "java-review-own-names-and-arity",
        files: &[
            (
                "Jwt.java",
                "public class Jwt { public static Decoded verify(String t) { return null; } }\nclass Decoded { String getSubject() { return \"\"; } }\n",
            ),
            (
                "Page.java",
                "public class Page<T> { public int total() { return 1; } }\n",
            ),
            (
                "Svc.java",
                "interface IService<T> { Resp<T> getById(long id); }\nclass Resp<T> { int code() { return 1; } }\nclass Item { }\ninterface ItemService extends IService<Item> { }\n",
            ),
            (
                "Chain.java",
                "class MFoo { int foo() { return 1; } }\nclass MBar { int foo() { return 2; } }\nclass MBase { MFoo make() { return null; } }\nclass MMid extends MBase { MBar make(int x) { return null; } }\nclass MSub extends MMid { }\n",
            ),
            (
                "Url.java",
                "import lombok.Data;\n@Data\nclass Url { private String url; private int other; public String getURL() { return url; } public int getOther(int i) { return i; } }\n",
            ),
            (
                "Use.java",
                "import static Jwt.verify;\nclass Use {\n    Page<String> page; ItemService svc; MSub sub;\n    void go() {\n        verify(\"t\").getSubject();\n        page.total();\n        svc.getById(1).code();\n        sub.make().foo();\n    }\n}\n",
            ),
        ],
        checks: &[
            Has(
                "Decoded.getSubject",
                "verify(\"t\").getSubject()",
                "exact: Decoded",
            ),
            Has("Page.total", "page.total()", "exact: Page"),
            Has("Resp.code", "svc.getById(1).code()", "exact: Resp"),
            Has("MFoo.foo", "sub.make().foo()", "exact: MFoo"),
            Not("MBar.foo", "sub.make().foo()", "exact"),
            Def("Url.getOther", "int getOther()"),
        ],
    },
    Case {
        lang: "java-inherited-generic-and-spring-data-returns",
        files: &[
            (
                "User.java",
                "public class User { public String name() { return \"\"; } public int age() { return 1; } public String zip() { return \"\"; } public String role() { return \"\"; } public String hat() { return \"\"; } public String mail() { return \"\"; } public String phone() { return \"\"; } }\n",
            ),
            (
                "Repos.java",
                "import org.springframework.data.jpa.repository.JpaRepository;\npublic interface Repos extends JpaRepository<User, Long> { }\n",
            ),
            (
                "BaseService.java",
                "public abstract class BaseService<T, ID> { public T find(ID id) { return null; } }\n",
            ),
            (
                "UserService.java",
                "public class UserService extends BaseService<User, Long> { }\n",
            ),
            (
                "Plain.java",
                "class Foo { int foo() { return 1; } }\nclass Base { Foo make() { return null; } }\nclass Sub extends Base { }\nclass Sub2 extends Sub { }\n",
            ),
            (
                "Ctl.java",
                "import org.springframework.http.ResponseEntity;\nimport org.springframework.web.client.RestTemplate;\npublic class Ctl {\n    Repos repos; UserService users; RestTemplate rest; Sub2 s2;\n    ResponseEntity<User> one() { return null; }\n    void go() {\n        repos.findById(1L).get().name();\n        repos.findAll().get(0).age();\n        repos.save(new User()).mail();\n        repos.findAll().stream().map(u -> u.hat()).toList();\n        users.find(1L).zip();\n        one().getBody().phone();\n        rest.getForObject(\"u\", User.class).role();\n        s2.make().foo();\n    }\n}\n",
            ),
        ],
        checks: &[
            Has(
                "User.name",
                "repos.findById(1L).get().name()",
                "exact: User",
            ),
            Has("User.age", "repos.findAll().get(0).age()", "exact: User"),
            Has("User.mail", "repos.save(new User()).mail()", "exact: User"),
            Has("User.hat", "u.hat()", "exact: User"),
            Has("User.zip", "users.find(1L).zip()", "exact: User"),
            Has("User.phone", "one().getBody().phone()", "exact: User"),
            Has("User.role", "rest.getForObject", "exact: User"),
            Has("Foo.foo", "s2.make().foo()", "exact: Foo"),
        ],
    },
    Case {
        lang: "java-mockito-verify-and-outer-helper",
        files: &[
            (
                "Svc.java",
                "public class Svc { public int stopAll() { return 1; } public void establish(String a, int b) {} }\n",
            ),
            (
                "SvcTest.java",
                "import org.mockito.Mock;\nimport static org.mockito.Mockito.*;\nclass SvcTest {\n    @Mock Svc svc;\n    void a() {\n        verify(svc).stopAll();\n        verify(svc, never()).establish(\"a\", 1);\n        doNothing().when(svc).establish(\"a\", 2);\n        var spy1 = spy(new Svc());\n        spy1.stopAll();\n    }\n    private Svc helper() { return svc; }\n    class Inner {\n        void b() { helper().stopAll(); }\n        void c() { svc.establish(\"x\", 9); }\n    }\n}\n",
            ),
        ],
        checks: &[
            Has("Svc.stopAll", "verify(svc).stopAll()", "exact: Svc"),
            Has(
                "Svc.establish",
                "verify(svc, never()).establish",
                "exact: Svc",
            ),
            Has(
                "Svc.establish",
                "doNothing().when(svc).establish",
                "exact: Svc",
            ),
            Has("Svc.stopAll", "spy1.stopAll()", "exact: Svc"),
            Has("SvcTest.helper", "helper().stopAll()", "exact: SvcTest"),
            Has("Svc.establish", "svc.establish(\"x\", 9)", "exact: Svc"),
        ],
    },
    Case {
        lang: "java-accessors-chain-and-qualified-method-ref",
        files: &[
            (
                "Cfg.java",
                "import lombok.Data;\nimport lombok.experimental.Accessors;\n@Data\n@Accessors(chain = true)\npublic class Cfg { private String host; private Item item; private Other other; }\nclass Item { int count() { return 1; } }\nclass Other { int count() { return 2; } Item getItem() { return null; } }\n",
            ),
            (
                "Use.java",
                "import java.util.List;\npublic class Use {\n    int go(Cfg c) { return c.setHost(\"h\").setItem(new Item()).getItem().count(); }\n    static class Inner { String label() { return \"\"; } }\n    void refs(List<Inner> ps) {\n        ps.stream().map(Use.Inner::label);\n        ps.stream().map(Inner::label);\n    }\n}\n",
            ),
        ],
        checks: &[
            Has(
                "Item.count",
                "setItem(new Item()).getItem().count()",
                "exact: Item",
            ),
            Has(
                "Inner.label",
                "Use.Inner::label",
                "exact: method ref: Inner",
            ),
            Has(
                "Inner.label",
                "map(Inner::label)",
                "exact: method ref: Inner",
            ),
        ],
    },
    Case {
        lang: "java-lombok-accessors-and-builder",
        files: &[
            (
                "User.java",
                "import lombok.*;\n@Data\n@Builder\npublic class User {\n    private String name;\n    @Getter(AccessLevel.NONE) private String secret;\n}\n",
            ),
            (
                "Account.java",
                "import lombok.*;\n@Getter @Setter\npublic class Account {\n    private User owner;\n    private boolean active;\n}\n",
            ),
            (
                "Service.java",
                "import java.util.List;\npublic class Service {\n    String run(Account acc) {\n        var built = User.builder().name(\"n\").build();\n        built.getName();\n        acc.setActive(true);\n        return acc.getOwner().getName();\n    }\n    List<String> names(List<User> us) { return us.stream().map(User::getName).toList(); }\n}\n",
            ),
        ],
        checks: &[
            Def("User.getName", "String getName()"),
            Def("Account.isActive", "boolean isActive()"),
            Not("User.getSecret", "getSecret", "exact"),
            Has("User.getName", "built.getName()", "exact: User"),
            Has("User.getName", "acc.getOwner().getName()", "exact: User"),
            Has("User.getName", "User::getName", "exact: method ref: User"),
        ],
    },
    Case {
        lang: "ts-callback-through-alias-chain",
        files: &[
            (
                "a.ts",
                "export class Req { text(): string { return ''; } }\nexport class Ctx { req: Req = new Req(); }\nexport type Handler<E = any> = (c: Ctx, next: () => void) => void;\nexport type Mw<E = any> = (c: Ctx) => Promise<void>;\nexport type H<E = any> = Handler<E> | Mw<E>;\nexport type Alias = Handler;\nexport class App {\n  use(h: H): void {}\n  on(h: Alias): void {}\n}\n",
            ),
            (
                "b.test.ts",
                "import { App } from './a';\nconst app = new App();\napp.use((c) => { c.req.text(); });\napp.on((c) => { c.req.text(); });\n",
            ),
        ],
        checks: &[
            Has("Req.text", "app.use((c)", "exact: Req"),
            Has("Req.text", "app.on((c)", "exact: Req"),
        ],
    },
    Case {
        lang: "csharp-nested-class-and-same-named-method",
        files: &[
            ("A.cs", "class Outer {\n    internal class Handler { }\n}\n"),
            (
                "B.cs",
                "class Wrapper {\n    public void Handler() { }\n}\n",
            ),
        ],
        checks: &[Def("Handler", "type Handler")],
    },
    Case {
        lang: "pascal-uses-if-else",
        files: &[(
            "u.pas",
            "unit u;\ninterface\nuses\n{$IF DEFINED(FPC)}\n  RTTI;\n{$ELSE}\n  System.Rtti;\n{$ENDIF}\ntype\n  THelper = class helper for TRttiType\n  public\n    function F(const A: Pointer): TObject;\n  end;\nimplementation\nend.\n",
        )],
        checks: &[Def("THelper", "type THelper")],
    },
    Case {
        lang: "pascal-else-type-survives-unrelated-error",
        files: &[(
            "b.pas",
            "unit b;\ninterface\ntype\n{$IFDEF MSWINDOWS}\n  TWin = class\n    procedure W;\n  end;\n{$ELSE}\n  TPosix = class\n    procedure P;\n  end;\n{$ENDIF}\nimplementation\nprocedure Broken;\nbegin\n  {$IFDEF FPC} if A then begin {$ELSE} if B then begin {$ENDIF}\n    X;\n  end;\n  ) ) );\nend;\nend.\n",
        )],
        checks: &[Def("TPosix", "type TPosix"), Def("TWin", "type TWin")],
    },
    Case {
        lang: "pascal-helper-parent-not-target",
        files: &[(
            "h.pas",
            "unit h;\ninterface\ntype\n  TBase = class\n  end;\n  TH = class helper(TBaseHelper) for TBase\n  end;\nimplementation\nend.\n",
        )],
        checks: &[Def("TH", "type TH : TBaseHelper`")],
    },
    Case {
        lang: "python-path-with-space",
        files: &[("app/my mod.py", "def hello_spaced():\n    pass\n")],
        checks: &[Def("app/my mod.py", "hello_spaced")],
    },
    Case {
        lang: "ts-describe-shadows-class",
        files: &[
            (
                "src/user.service.ts",
                "@Injectable({ providedIn: 'root' })\nexport class UserService {\n  login(): void {}\n}\n",
            ),
            (
                "src/user.service.spec.ts",
                "describe('UserService', () => {\n  it('logs in', () => {});\n});\n",
            ),
        ],
        checks: &[Def("UserService", "type UserService")],
    },
    Case {
        lang: "pascal-class-helper",
        files: &[(
            "u.pas",
            "unit u;\ninterface\ntype\n  TFoo = class(TObject)\n  end;\n  TFooHelper = class helper for TFoo\n    procedure Hello;\n  end;\nimplementation\nprocedure TFooHelper.Hello;\nbegin\nend;\nend.\n",
        )],
        checks: &[Def("TFooHelper", "type TFooHelper")],
    },
    Case {
        lang: "rust-unwrap-import",
        files: &[
            (
                "src/low.rs",
                "pub struct Sep;\nimpl Sep {\n    pub fn into_bytes(self, n: i32) -> Vec<u8> { Vec::new() }\n}\npub struct LowArgs {\n    pub sep: Sep,\n}\n",
            ),
            (
                "src/parse.rs",
                "use crate::low::LowArgs;\npub fn parse_low(n: i32) -> anyhow::Result<LowArgs> {\n    unimplemented!()\n}\n",
            ),
            (
                "src/main.rs",
                "mod low;\nmod parse;\nuse crate::parse::parse_low;\nfn main() {\n    let args = parse_low(1).unwrap();\n    args.sep.into_bytes(1);\n    let a2 = parse_low(2).expect(\"args\");\n    assert_eq!(a2.sep.into_bytes(2), Vec::new());\n}\n",
            ),
        ],
        checks: &[
            Has("Sep.into_bytes", "args.sep.into_bytes(1)", "exact: Sep"),
            Has("Sep.into_bytes", "a2.sep.into_bytes(2)", "exact: Sep"),
        ],
    },
    Case {
        lang: "rust-macro-ctor-index",
        files: &[(
            "src/lib.rs",
            r#"pub struct TestCommand;
impl TestCommand {
    pub fn run(&mut self, n: i32) {}
}
pub struct Other;
impl Other {
    pub fn run(&mut self, n: i32) {}
    pub fn with_depth(self, n: i32) -> Other { self }
    pub fn unwrap_end(&self, n: i32) {}
}
pub enum Error {
    Io(i32),
}
impl Error {
    pub fn with_depth(self, n: i32) -> Error { self }
}
pub struct Message;
impl Message {
    pub fn unwrap_end(&self, n: i32) {}
}
fn decode() -> Vec<Message> { Vec::new() }
rgtest!(single_file, |o: Other, mut cmd: TestCommand| {
    cmd.run(1);
    o.run(2);
    assert_eq!(cmd.run(3), ());
});
pub fn go(e: i32, p: Other) {
    Error::Io(e).with_depth(4);
    let w = Error::Io(e);
    w.with_depth(5);
    p.with_depth(6);
    let msgs = decode();
    msgs[0].unwrap_end(7);
    let m = &msgs[1];
    m.unwrap_end(8);
    p.unwrap_end(9);
}
"#,
        )],
        checks: &[
            Has("TestCommand.run", "cmd.run(1)", "exact: TestCommand"),
            Has("TestCommand.run", "cmd.run(3)", "exact: TestCommand"),
            Not("TestCommand.run", "o.run(2)", ""),
            Has("Error.with_depth", "with_depth(4)", "exact: Error"),
            Has("Error.with_depth", "w.with_depth(5)", "exact: Error"),
            Not("Error.with_depth", "p.with_depth(6)", ""),
            Has(
                "Message.unwrap_end",
                "msgs[0].unwrap_end(7)",
                "exact: Message",
            ),
            Has("Message.unwrap_end", "m.unwrap_end(8)", "exact: Message"),
            Not("Message.unwrap_end", "p.unwrap_end(9)", ""),
        ],
    },
    Case {
        lang: "ts-callback-params",
        files: &[(
            "app.ts",
            "export class Sink { write(n: number) {} }\nexport class Other { write(n: number) {} }\nexport const withSink = (n: number, cb: (s: Sink) => Promise<void>) => {};\nexport function withOther(cb: (o: Other, i: number) => void) {}\nexport class Box { each(cb: (s: Sink) => void) {} }\nfunction run(b: Box, u) {\n  withSink(0, async (s) => { s.write(1) });\n  withOther((o) => o.write(2));\n  b.each(s => s.write(3));\n  u.each((s) => s.write(4));\n}\n",
        )],
        checks: &[
            Has("Sink.write", "s.write(1)", "callback of withSink()"),
            Has("Sink.write", "s.write(3)", "callback of each()"),
            Not("Sink.write", "o.write(2)", ""),
            Has("Other.write", "o.write(2)", "exact"),
            // `u` is unknown: its `each` callback is not typed from `Box.each` by name.
            Not("Sink.write", "s.write(4)", ""),
        ],
    },
    Case {
        lang: "ruby-rack",
        files: &[
            (
                "lib/rack.rb",
                "module Rack\n  class MockRequest\n    def get(n)\n    end\n  end\n\n  class Response\n    attr_reader :headers\n\n    module Helpers\n      def set_cookie(n)\n      end\n\n      def location\n        get_header(6)\n      end\n    end\n\n    include Helpers\n\n    class Raw\n      include Helpers\n\n      def get_header(k)\n      end\n    end\n  end\n\n  class Request\n    class << self\n      attr_accessor :forwarded_priority\n    end\n\n    module Helpers\n      def forwarded_priority\n        Request.forwarded_priority\n      end\n\n      def body\n        get_header(7)\n      end\n    end\n\n    include Helpers\n  end\n\n  class Other\n    def get(n)\n    end\n  end\nend\n",
            ),
            (
                "spec/rack_spec.rb",
                "describe Rack::MockRequest do\n  it \"gets\" do\n    Rack::MockRequest.new(1).get(1)\n    req = Rack::MockRequest.new(2)\n    req.get(2)\n    Rack::Other.new.get(3)\n    res = Rack::Response.new\n    res.set_cookie(4)\n    res.headers[\"x\"]\n  end\nend\n\napp = lambda { |env|\n  response = Rack::Response.new\n  response.set_cookie(5)\n}\n",
            ),
        ],
        checks: &[
            Has(
                "MockRequest.get",
                "MockRequest.new(1).get(1)",
                "exact: MockRequest",
            ),
            Has("MockRequest.get", "req.get(2)", "exact: MockRequest"),
            Not("MockRequest.get", "get(3)", ""),
            Has(
                "Helpers.set_cookie",
                "res.set_cookie(4)",
                "hierarchy: Response",
            ),
            Has(
                "Helpers.set_cookie",
                "response.set_cookie(5)",
                "hierarchy: Response",
            ),
            Def("Response.headers", "attr_reader :headers"),
            Has("Response.headers", "res.headers", "exact: Response"),
            // `Raw` includes the `Helpers` nested beside it, not `Request::Helpers`.
            Has("Raw.get_header", "get_header(6)", "hierarchy: Helpers"),
            Not("Raw.get_header", "get_header(7)", ""),
            // An included module adds instance methods; `Request.x` is a class method.
            Not(
                "Helpers.forwarded_priority",
                "Request.forwarded_priority",
                "",
            ),
        ],
    },
    Case {
        lang: "vb-extension",
        files: &[(
            "Ext.vb",
            "Imports System.Runtime.CompilerServices\nPublic Class Crate\nEnd Class\nPublic Module CrateExt\n    <Extension()>\n    Public Function IsOpen(c As Crate) As Boolean\n        Return True\n    End Function\n    <Extension> Public Sub Seal(c As Crate)\n    End Sub\n    Sub Run()\n        Dim c = New Crate()\n        If c.IsOpen() Then c.Seal()\n    End Sub\nEnd Module\n",
        )],
        checks: &[
            Has("CrateExt.IsOpen", "c.IsOpen()", "extension on Crate"),
            Has("CrateExt.Seal", "c.Seal()", "extension on Crate"),
        ],
    },
    Case {
        lang: "csharp-extension",
        files: &[(
            "Registrar.cs",
            r#"using System.Collections.Generic;
public class Bag { public void Fill(int v) {} }
public class Crate {}
public class BigCrate : Crate {}
public static class Registrar {
    private static void Fill<T>(this IList<T> list, T value) {}
    private static bool IsOpen(this Crate c) => true;
    static void Run(BigCrate big, Bag bag) {
        var items = new List<int>();
        items.Fill(1);
        bag.Fill(2);
        var c = new Crate();
        if (c.IsOpen()) {}
        if (big.IsOpen()) {}
        if (Find().IsOpen()) {}
    }
}
"#,
        )],
        checks: &[
            Has("Registrar.Fill", "items.Fill(1)", "extension"),
            // `Bag` is a repo type that is not an `IList`: its own `Fill`.
            Not("Registrar.Fill", "bag.Fill(2)", ""),
            Has(
                "Registrar.IsOpen",
                "c.IsOpen()",
                "exact: extension on Crate",
            ),
            Has(
                "Registrar.IsOpen",
                "big.IsOpen()",
                "exact: extension on BigCrate",
            ),
            Has("Registrar.IsOpen", "Find().IsOpen()", "unresolved"),
        ],
    },
    Case {
        lang: "vb-interpolated-holes",
        files: &[(
            "Fmt.vb",
            "Class Fmt\n    Private Function Quote(s As String) As String\n        Return s\n    End Function\n    Sub Go(o As String)\n        Dim a = \"@{ \" & $\"v {Quote(o & 1)} = x;\" & \" }\"\n        Dim b = $\"{Quote($\"in {Quote(o & 2)}\")}\"\n        Dim c = $\"{Quote(\"a}\"\"b\")} {Quote(o & 3)}\"\n        Dim d = $\"{Quote(\"it's\")}\" & Quote(o & 6)\n        Dim e = $\"{{Quote(o & 4)}}\" & \"{Quote(o & 5)}\"\n    End Sub\nEnd Class\n",
        )],
        checks: &[
            Has("Fmt.Quote", "Quote(o & 1)", "exact"),
            Has("Fmt.Quote", "Quote(o & 2)", "exact"),
            Has("Fmt.Quote", "Quote(o & 3)", "exact"),
            Has("Fmt.Quote", "Quote(o & 6)", "exact"),
            Not("Fmt.Quote", "Quote(o & 4)", ""),
        ],
    },
    Case {
        lang: "review-followups",
        files: &[
            (
                "Fmt.swift",
                r#"enum Encoding {
    static func json() -> Encoding { .init() }
}
enum Format {
    static func json() -> Format { .init() }
}
func send(_ f: Format) {}
func go() {
    send(.json())
}
"#,
            ),
            (
                "pool.pas",
                "unit Pool;\ninterface\ntype\n  TPool = class\n  public\n    function Pop: Integer;\n  end;\n  TStack = class(TObjectQueue)\n  end;\nimplementation\nfunction TPool.Pop: Integer;\nbegin\nend;\nprocedure Run(s: TStack);\nvar\n  n: Integer;\nbegin\n  n := s.Pop;\nend;\nend.\n",
            ),
        ],
        checks: &[
            // Two types define a static `json`: `.json()` is not attributed to either.
            Not("Encoding.json", "send(.json())", ""),
            // `s` is a repo class without `Pop`: its inherited RTL `Pop` is not `TPool.Pop`.
            Not("Pop", "n := s.Pop;", ""),
        ],
    },
    Case {
        lang: "pascal-parenless",
        files: &[(
            "app.pas",
            "unit App;\ninterface\ntype\n  TPool = class\n  public\n    function Pop: Integer;\n    function Size: Integer;\n    class procedure Shutdown;\n  end;\n  TOther = class\n  public\n    FSize: Integer;\n    property Size: Integer read FSize;\n  end;\nimplementation\nfunction TPool.Pop: Integer;\nbegin\n  Result := Size;\nend;\nfunction TPool.Size: Integer;\nbegin\nend;\nclass procedure TPool.Shutdown;\nbegin\nend;\nprocedure Run(p: TPool; o: TOther; q: TQueue);\nvar\n  n: Integer;\nbegin\n  n := p.Pop;\n  n := q.Pop;\n  n := o.Size;\n  p.Shutdown;\nend;\ninitialization\nfinalization\n  TPool.Shutdown;\nend.\n",
        )],
        checks: &[
            Has("Shutdown", "TPool.Shutdown;", ""),
            Has("TPool.Shutdown", "p.Shutdown;", "exact: TPool"),
            Has("TPool.Pop", "p.Pop;", "method ref: TPool"),
            Has("Pop", "q.Pop;", "unresolved"),
            Not("TPool.Pop", "q.Pop;", ""),
            Has("Size", "Result := Size;", "method ref: TPool"),
            Not("Size", "o.Size;", ""),
        ],
    },
    Case {
        lang: "pascal-parenless-free",
        files: &[(
            "app.pas",
            "unit App;\ninterface\ntype\n  TPool = class\n  public\n    function Pop: Integer;\n  end;\nimplementation\nfunction Helper: Integer;\nbegin\nend;\nfunction TPool.Pop: Integer;\nbegin\n  Result := Helper;\n  WriteLn(Helper);\nend;\nend.\n",
        )],
        checks: &[
            // A free routine read without `()` inside a method is still its call.
            Has("Helper", "Result := Helper;", "unresolved"),
            Has("Helper", "WriteLn(Helper);", "unresolved"),
        ],
    },
    Case {
        lang: "suffix-query-retry",
        files: &[(
            "src/lib.rs",
            "pub fn helper() {}\npub fn run() {\n    helper();\n}\n",
        )],
        checks: &[
            // `helper!` / `helper?` are not Rust names: the query falls back to `helper`.
            Def("helper!", "pub fn helper()"),
            Def("helper?", "pub fn helper()"),
        ],
    },
    Case {
        lang: "ts-type-literal-and-generic-lines",
        files: &[(
            "app.ts",
            r#"interface Router {
  <P extends string>(path: P): void
  <P extends string>(path: P, n: number): void
}
type Store<T> = {
  getStore(n: number): T | undefined
  run<R>(store: T, callback: () => R): R
}
export abstract class FetchLike {
  abstract waitUntil(n: number): void
}
function go(s: Store<number>, f: FetchLike): void {
  s.getStore(21);
  f.waitUntil(22);
}
"#,
        )],
        checks: &[
            Def("Store.getStore", "[Store] `getStore("),
            Def("Store.run", "[Store]"),
            Def("FetchLike.waitUntil", "[FetchLike] `abstract waitUntil("),
            Has("Store.getStore", "s.getStore(21)", "exact: Store"),
            Has("FetchLike.waitUntil", "f.waitUntil(22)", "exact: FetchLike"),
        ],
    },
    Case {
        lang: "swift-implicit-member",
        files: &[(
            "App.swift",
            r#"struct Endpoint {
    static func basicAuth() -> Endpoint { Endpoint() }
}
class Other {
    func go() {}
}
class Session {
    func request(_ e: Endpoint) {}
}
func run(s: Session) {
    s.request(.basicAuth())
}
"#,
        )],
        checks: &[
            Has("basicAuth", ".basicAuth()", "unresolved"),
            Has(
                "Endpoint.basicAuth",
                ".basicAuth()",
                "probable: implicit member",
            ),
            Not("Other.basicAuth", ".basicAuth()", ""),
        ],
    },
    Case {
        lang: "dart-type-args",
        files: &[(
            "app.dart",
            r#"class Storage {
  T read<T>() => throw 0;
}
T lookup<T>() => throw 0;
class Box<T> {
  Box(T v);
}
void run(Storage s) {
  lookup<int>();
  s.read<Storage>();
  var b = Box<int>(1);
}
"#,
        )],
        checks: &[
            Has("lookup", "lookup<int>()", "exact: direct"),
            Has("Storage.read", "s.read<Storage>()", "exact: Storage"),
            Has("Box", "Box<int>(1)", "exact: new"),
        ],
    },
    Case {
        lang: "java-annotation",
        files: &[(
            "SerializedName.java",
            r#"public @interface SerializedName {
    String value();
    String[] alternate() default {};
}
class User {
    @SerializedName(value = "n", alternate = {"x"})
    String name;
    String[] names(SerializedName a) { return a.alternate(); }
}
"#,
        )],
        checks: &[
            Def("SerializedName", "type SerializedName"),
            Def("SerializedName.alternate", "alternate() default"),
            Has(
                "SerializedName.alternate",
                "a.alternate()",
                "exact: SerializedName",
            ),
        ],
    },
    Case {
        lang: "cpp-export-macro",
        files: &[
            (
                "node.h",
                r#"#define XML_LIB
class XML_LIB Node {
 public:
  Node* FirstChild() const { return first_; }
 private:
  Node* first_;
};
class XML_LIB Element : public Node {
 public:
  int IntValue() const {
    return 0;
  }
  void Walk();
};
"#,
            ),
            (
                "node.cpp",
                r#"#include "node.h"
void Element::Walk() {
  if ( FirstChild() ) {}
}
"#,
            ),
        ],
        checks: &[
            Def("Element.IntValue", "IntValue"),
            Def("Node.FirstChild", "FirstChild"),
            Has("Node.FirstChild", "if ( FirstChild() )", "Element"),
        ],
    },
    Case {
        lang: "elixir-gaps",
        files: &[(
            "g.ex",
            r#"defmodule Guards do
  defguard is_pos(x) when is_integer(x) and x > 0
  defmacro wrap(x), do: x

  def escape(data) when is_binary(data) do
    data
  end

  def escape(data) when is_pos(data), do: data

  def token do
    1
  end

  defp valid?(a), do: a

  def run(d) do
    escape(d)
    valid?(16)
    Guards.valid?(17)
  end
end
"#,
        )],
        checks: &[
            Def("escape", "escape"),
            Not("escape", "def escape(data)", ""),
            Def("token", "token"),
            Def("wrap", "wrap"),
            Def("is_pos", "is_pos"),
            Has("is_pos", "when is_pos(data)", "exact: direct"),
            Def("valid?", "valid?"),
            Has("valid?", "valid?(16)", "exact: direct"),
            Has("Guards.valid?", "Guards.valid?(17)", "exact: Guards"),
        ],
    },
    Case {
        lang: "lua-assigned-fns",
        files: &[(
            "m.lua",
            "local M = {}\n\nlocal dirname = function(p)\nend\n\nM.pop = function(self)\n  dirname(1)\nend\n\nfunction M.new()\n  local cb = function() dirname(2) end\nend\n\nreturn M\n",
        )],
        checks: &[
            Def("dirname", "local dirname = function(p)"),
            Def("M.pop", "M.pop = function(self)"),
            Has("dirname", "dirname(1)", "in `M.pop`"),
            Has("dirname", "dirname(2)", "in `M.new`"),
        ],
    },
    Case {
        lang: "java-gaps",
        files: &[(
            "A.java",
            r#"import java.util.List;
import java.util.function.Supplier;
class Storage {
    void save(String s) {}
    int size;
    static Storage make() { return new Storage(); }
}
class App {
    void run(List<String> xs, Storage st) {
        xs.forEach(st::save);
        xs.forEach(this::log);
        Supplier<Storage> f = Storage::new;
        System.out.println(st.size);
    }
    void log(String s) {}
}
"#,
        )],
        checks: &[
            Has("Storage.save", "st::save", "method ref: Storage"),
            Has("App.log", "this::log", "method ref: App"),
            Has("Storage", "return new Storage()", "exact: new"),
            Has("Storage", "Storage::new", "exact"),
            Not("size", "st.size", ""),
        ],
    },
    Case {
        lang: "java-deep",
        files: &[
            (
                "Storage.java",
                r#"public class Storage implements AutoCloseable {
    public void save(int n) {}
    public Storage child() { return new Storage(); }
    public static Builder builder() { return new Builder(); }
    @Override public void close() {}
    public static class Builder {
        public Builder name(String n) { return this; }
        public Storage build() { return new Storage(); }
    }
}
"#,
            ),
            (
                "Repo.java",
                "public interface Repo<T> { T find(long id); }\n",
            ),
            (
                "Color.java",
                r#"public enum Color {
    RED("r");
    private final String code;
    Color(String code) { this.code = code; }
    public String label() { return code; }
}
"#,
            ),
            (
                "Service.java",
                r#"import java.util.List;
public class Service {
    private Storage storage;
    private Repo<Storage> repo;
    private List<Storage> all;
    void run(Object o) {
        Storage.builder().name("x").build().save(5);
        for (Storage s : all) { s.save(6); }
        try (Storage t = new Storage()) { t.save(7); }
        if (o instanceof Storage m) { m.save(8); }
        ((Storage) o).save(9);
        repo.find(1L).save(11);
        storage.child().save(12);
        all.forEach(s -> s.save(13));
        all.stream().filter(s -> s != null).forEach(s -> s.save(14));
        Storage[] arr = new Storage[2];
        arr[0].save(18);
        all.get(0).save(19);
        storage.filter(20).save(20);
        Color.RED.label();
    }
}
"#,
            ),
        ],
        checks: &[
            Has("Storage.save", "build().save(5)", "exact"),
            Has("Storage.save", "s.save(6)", "exact"),
            Has("Storage.save", "t.save(7)", "exact"),
            Has("Storage.save", "m.save(8)", "exact"),
            Has("Storage.save", "save(9)", "exact: Storage (cast)"),
            Has("Storage.save", "save(11)", "exact"),
            Has("Storage.save", "save(12)", "exact"),
            Has("Storage.save", "save(13)", "exact: Storage (element)"),
            Has("Storage.save", "save(14)", "exact: Storage (element)"),
            Has("Storage.save", "save(18)", "exact"),
            Has("Storage.save", "save(19)", "exact"),
            Not("Storage.save", "save(20)", "exact"),
            Has("Color.label", "Color.RED.label()", "exact"),
        ],
    },
    Case {
        lang: "csharp-deep",
        files: &[
            (
                "Storage.cs",
                r#"public interface IStorage { void Save(int n); }
public class Storage : IStorage {
    public string Name { get; set; } = "";
    public void Save(int n) {}
    public async Task<Storage> LoadAsync() => new Storage();
}
public enum Color { Red, Green }
public record Point(int X, int Y);
public static class StorageExtensions {
    public static Storage Touch(this Storage s) => s;
}
"#,
            ),
            (
                "Service.cs",
                r#"using System.Linq;
public class Service(IStorage injected) {
    private readonly Storage _storage = new();
    private readonly List<Storage> _all = new();
    public async Task Run(object o, Storage[] arr) {
        foreach (var s in _all) s.Save(5);
        _all.ForEach(s => s.Save(6));
        _all.Where(s => s != null).First().Save(7);
        _storage?.Save(9);
        if (o is Storage m) m.Save(10);
        ((Storage)o).Save(11);
        (o as Storage).Save(12);
        arr[0].Save(13);
        _all[0].Save(14);
        (await _storage.LoadAsync()).Save(17);
        _storage.Touch().Save(18);
        injected.Save(19);
        _storage.Bogus(25).Save(25);
        var n = _storage.Name;
        var c = Color.Red;
        var p = new Point(1, 2);
        var x = p.X;
    }
}
"#,
            ),
        ],
        checks: &[
            Has("Storage.Save", "s.Save(5)", "exact: Storage (element)"),
            Has("Storage.Save", "s.Save(6)", "exact: Storage (element)"),
            Has("Storage.Save", "Save(7)", "exact"),
            Has("Storage.Save", "Save(9)", "exact"),
            Has("Storage.Save", "m.Save(10)", "exact"),
            Has("Storage.Save", "Save(11)", "exact: Storage (cast)"),
            Has("Storage.Save", "Save(12)", "exact: Storage (cast)"),
            Has("Storage.Save", "Save(13)", "exact"),
            Has("Storage.Save", "Save(14)", "exact"),
            Has("Storage.Save", "Save(17)", "exact"),
            Has("Storage.Save", "Save(18)", "exact"),
            Has("Storage.Save", "injected.Save(19)", "hierarchy: IStorage"),
            Not("Storage.Save", "Save(25)", "exact"),
            Def("Storage.Touch", "Touch(this Storage s)"),
            Def("Storage.Name", "Name { get; set; }"),
            Has("Storage.Name", "_storage.Name", "exact: access: Storage"),
            Def("Color", "type Color"),
            Has("Color.Red", "Color.Red", "exact: access: Color"),
            Has("Point.X", "p.X", "exact: access: Point"),
        ],
    },
    Case {
        lang: "ts-deep",
        files: &[
            (
                "src/storage.ts",
                r#"export interface IStorage { save(n: number): void; }
export class Storage implements IStorage {
  name = "";
  save(n: number): void {}
  get self(): Storage { return this; }
}
export enum Color { Red = "r", Green }
"#,
            ),
            (
                "src/utils.ts",
                "export function parse(s: string): number { return 1; }\n",
            ),
            (
                "src/service.ts",
                r#"import { Storage, IStorage, Color } from './storage';
import * as utils from './utils';
export class Service {
  private all: Storage[] = [];
  constructor(private storage: Storage, private injected: IStorage) {}
  run(o: unknown) {
    for (const s of this.all) s.save(3);
    this.all.forEach(s => s.save(4));
    this.all.filter(s => !!s).forEach((s) => s.save(5));
    (o as Storage).save(8);
    (<Storage>o).save(9);
    (o as any).save(91);
    this.all[0].save(10);
    this.storage.self.save(16);
    this.injected.save(17);
    if (o instanceof Storage) {
      o.save(20);
    }
    const c = Color.Red;
    const n = this.storage.name;
    utils.parse("x");
  }
}
"#,
            ),
            (
                "go/storage/s.go",
                "package storage\n\nfunc Open(p string) int { return 1 }\n",
            ),
            (
                "go/app/a.go",
                "package app\n\nimport \"ex/storage\"\n\nfunc Run() { storage.Open(\"x\") }\n",
            ),
        ],
        checks: &[
            Has("Storage.save", "s.save(3)", "exact: Storage (element)"),
            Has("Storage.save", "s.save(4)", "exact: Storage (element)"),
            Has("Storage.save", "s.save(5)", "exact: Storage (element)"),
            Has("Storage.save", "save(8)", "exact: Storage (cast)"),
            Has("Storage.save", "save(9)", "exact: Storage (cast)"),
            Not("Storage.save", "save(91)", "exact"),
            Has("Storage.save", "save(10)", "exact"),
            Has("Storage.save", "self.save(16)", "exact"),
            Has("Storage.save", "injected.save(17)", "hierarchy: IStorage"),
            Has("Storage.save", "o.save(20)", "exact"),
            Def("Color", "type Color"),
            Has("Color.Red", "Color.Red", "exact: access: Color"),
            Has("Storage.name", "storage.name", "exact: access: Storage"),
            Has("Storage.self", "storage.self", "exact: access: Storage"),
            Def("utils.parse", "function parse"),
            Def("storage.Open", "func Open"),
        ],
    },
    Case {
        lang: "oss-regressions",
        files: &[
            (
                "src/el.ts",
                r#"import { ModuleRef } from '@nestjs/core';
export const newElement = (n: number) => n;
export const build = (k: number) => {
  newElement(1);
};
export const drag = ({ newElement }: { newElement: number }) => {
  use(newElement);
};
export const other = (newElement: number) => use(newElement);
const helper = { get() { return 1; } };
"#,
            ),
            (
                "src/Todo.cs",
                r#"public class TodoItem { public string Title { get; set; } }
public interface IDb { DbSet<TodoItem> TodoItems { get; } }
public class Handler {
    private readonly IDb _context;
    public async Task Handle(int id) {
        var entity = await _context.TodoItems.FirstOrDefaultAsync(x => x.Id == id);
        entity.Title = "x";
    }
}
"#,
            ),
        ],
        checks: &[
            Has("newElement", "newElement(1)", "exact"),
            Not("newElement", "use(newElement)", "function ref"),
            Not("ModuleRef.get", "get()", ""),
            Has("TodoItem.Title", "entity.Title", "exact: access: TodoItem"),
        ],
    },
    Case {
        lang: "remaining-gaps",
        files: &[
            (
                "j/Storage.java",
                r#"import java.util.Optional;
public class Storage {
    private String name;
    public void save(int n) {}
    public Storage child() { return this; }
    public String label() { return name; }
}
class Use {
    void run(Storage storage, Repo repo) {
        Optional.ofNullable(storage).ifPresent(s -> s.save(15));
        Storage m = mock(Storage.class);
        m.save(16);
        storage.child().name = "x";
    }
}
"#,
            ),
            (
                "c/Todo.cs",
                r#"public class TodoItem : BaseEntity {
    private bool _done;
    public string Title { get; set; }
    public bool Done {
        get => _done;
        set { _done = value; AddDomainEvent(1); }
    }
    public string Show() => Title;
}
public class BaseEntity { public void AddDomainEvent(int e) {} }
public class Tests {
    void Run(List<TodoItem> items) {
        var repo = Substitute.For<IRepo>();
        repo.Load(1);
        var sp = services.GetRequiredService<IRepo>();
        sp.Load(2);
        items.Select(s => s).ToList().ForEach(s => s.Show());
    }
}
public interface IRepo { void Load(int n); }
"#,
            ),
            (
                "t/app.ts",
                r#"export class Scene {
  getElements = (id: string): number[] => {
    return this.load(1);
  };
  load(n: number) { return []; }
}
export const actions = {
  perform: (els: number[]) => {
    helper(2);
  },
};
@Injectable()
export class Svc {}
export function helper(n: number) {}
export function Injectable() { return (t: any) => t; }
"#,
            ),
        ],
        checks: &[
            Has("Storage.save", "s.save(15)", "exact"),
            Has("Storage.save", "m.save(16)", "exact"),
            Has("Storage.name", "child().name", "exact: access: Storage"),
            Has("Storage.name", "return name", "exact: access: Storage"),
            Has("IRepo.Load", "repo.Load(1)", "exact"),
            Has("IRepo.Load", "sp.Load(2)", "exact"),
            Has("TodoItem.Show", "s.Show()", "exact"),
            Has("TodoItem.Title", "=> Title", "exact: access: TodoItem"),
            Has(
                "BaseEntity.AddDomainEvent",
                "AddDomainEvent(1)",
                "in `TodoItem.Done`",
            ),
            Has("Scene.load", "this.load(1)", "in `Scene.getElements`"),
            Def("Scene.getElements", "getElements"),
            Def("perform", "perform"),
            Has("Injectable", "@Injectable()", "in `Svc`"),
            Has("helper", "helper(2)", "in `actions.perform`"),
        ],
    },
    Case {
        lang: "oss-round2",
        files: &[
            (
                "c/Ctx.cs",
                r#"using NSubstitute;
public interface IApplicationDbContext { DbSet<TodoList> TodoLists { get; } }
public class AppDbContext : IApplicationDbContext {
    public DbSet<TodoList> TodoLists => Set<TodoList>();
}
public interface IUser { string Id { get; } }
public class TodoList { public string Title { get; set; } public int Price { get; set; } }
public static class StorageExtensions { public static void Touch(this TodoList l, int n) {} }
public interface IRepo { void Load(int n); }
public class Box<A, B> { public string Title { get; set; } }
public enum OrderStatus { Shipped }
public class Order {
    public OrderStatus OrderStatus { get; set; }
    void Ship() {
        Fail(OrderStatus.Shipped);
        OrderStatus = OrderStatus.Shipped;
    }
    void Fail(OrderStatus status) {}
}
public class Handler {
    private readonly IApplicationDbContext _context;
    private readonly IUser _user;
    async Task Run(Cmd request, EntityTypeBuilder<TodoList> builder, IRepo repo) {
        var list = new TodoList { Title = request.Title };
        var exists = await _context.TodoLists.AnyAsync(l => l.Title == "x");
        builder.Property(t => t.Price);
        var id = _user.Id;
        repo.Received(1).Load(3);
        list.Touch(4);
        var b = new Box<string, int> { Title = "y" };
    }
}
"#,
            ),
            (
                "j/User.java",
                "public class User { String getName() { return \"\"; } }\n",
            ),
            (
                "j/Order.java",
                "public class Order {\n    User user;\n    String n() {\n        return user.getName();\n    }\n    boolean b() {\n        return user instanceof Object;\n    }\n}\n",
            ),
            (
                "page/page.go",
                "package page\n\nimport \"x/resource\"\n\ntype Page interface {\n\tresource.Titled\n}\n",
            ),
            (
                "resource/r.go",
                "package resource\n\ntype Titled interface {\n\tTitle() string\n}\n",
            ),
            (
                "navigation/menu.go",
                "package navigation\n\ntype Page interface {\n\tTitle() string\n}\n",
            ),
            (
                "cmd/list.go",
                "package cmd\n\nimport \"x/page\"\n\nfunc f(p page.Page) string {\n\treturn p.Title()\n}\n",
            ),
            (
                "t/render.ts",
                r#"export function newElement(n: number) { return n; }
export function render(state: any) {
  const { newElement, scene } = state;
  [1].map(newElement);
}
export function paint(state: any, outlet: any) {
  const { newElement: renamed } = state;
  const v = outlet[newElement];
  [2].map(newElement);
}
"#,
            ),
        ],
        checks: &[
            Has(
                "IApplicationDbContext.TodoLists",
                "_context.TodoLists",
                "access: IApplicationDbContext",
            ),
            Def(
                "IApplicationDbContext.TodoLists",
                "DbSet<TodoList> TodoLists { get; }",
            ),
            Has("IUser.Id", "_user.Id", "access: IUser"),
            Has(
                "TodoList.Title",
                "Title = request.Title",
                "access: TodoList",
            ),
            Has("TodoList.Title", "l.Title ==", "access: TodoList"),
            Has("TodoList.Price", "t.Price", "access: TodoList"),
            Has("Box.Title", "Title = \"y\"", "access: Box"),
            Not("TodoList.Title", "Title = \"y\"", ""),
            Not("Order.OrderStatus", "Fail(OrderStatus.Shipped)", ""),
            Has(
                "Order.OrderStatus",
                "OrderStatus = OrderStatus.Shipped",
                "access: Order",
            ),
            Not("Order.OrderStatus", "void Fail(OrderStatus status)", ""),
            Has("Page.Title", "p.Title()", "page.Page"),
            Has("Order.user", "return user.getName()", "access: Order"),
            Has("Order.user", "user instanceof", "access: Order"),
            Has("IRepo.Load", "Received(1).Load(3)", "exact"),
            Def("StorageExtensions.Touch", "Touch(this TodoList l"),
            Not("newElement", "[1].map(newElement)", "function ref"),
            Has("newElement", "[2].map(newElement)", "function ref"),
        ],
    },
    Case {
        lang: "round3",
        files: &[
            // Java beans: getter/setter calls count as field reads/writes.
            (
                "j/Owner.java",
                r#"public class Owner {
    private String lastName;
    public String getLastName() {
        return lastName;
    }
    public void setLastName(String v) {
        this.lastName = v;
    }
}
"#,
            ),
            (
                "j/Pet.java",
                "public class Pet { public String getLastName() { return \"\"; } }\n",
            ),
            (
                "j/Person.java",
                "@lombok.Getter\npublic class Person { private String email; }\n",
            ),
            (
                "j/Use.java",
                r#"public class Use {
    void run(Owner owner, Pet pet, Person person) {
        owner.getLastName();
        owner.setLastName("x");
        pet.getLastName();
        person.getEmail();
    }
}
"#,
            ),
            // Helper types reached through imports, in files not named after them.
            (
                "ts/storage.ts",
                "export class Storage { save(n: number) {} }\n",
            ),
            (
                "ts/data/models.ts",
                "export class Repo<T> { find(id: number): T { return null as any; } }\n",
            ),
            (
                "ts/app.ts",
                "import { Repo } from './data/models.js';\nimport { Storage } from './storage';\nexport function run(repo: Repo<Storage>) {\n  repo.find(1).save(7);\n}\n",
            ),
            (
                "py/storage.py",
                "class Storage:\n    def save(self, n):\n        pass\n",
            ),
            (
                "py/data/core.py",
                "from storage import Storage\n\nclass Repo:\n    def store(self) -> Storage:\n        return Storage()\n",
            ),
            (
                "py/services/core.py",
                "from data.core import Repo\n\nclass Service:\n    def repo(self) -> Repo:\n        return Repo()\n",
            ),
            (
                "py/app.py",
                "from services.core import Service\n\ndef run(svc: Service):\n    svc.repo().store().save(8)\n",
            ),
            (
                "go/storage/storage.go",
                "package storage\n\ntype Storage struct{}\n\nfunc (s *Storage) Save(n int) {}\n",
            ),
            (
                "go/repo/store.go",
                "package repo\n\nimport \"example.com/app/storage\"\n\ntype Repo struct{}\n\nfunc (r *Repo) Store() *storage.Storage { return nil }\n",
            ),
            (
                "go/service/svc.go",
                "package service\n\nimport \"example.com/app/repo\"\n\ntype Service struct{}\n\nfunc (s *Service) Repo() *repo.Repo { return nil }\n",
            ),
            (
                "go/main.go",
                "package main\n\nimport \"example.com/app/service\"\n\nfunc run(svc *service.Service) {\n\tsvc.Repo().Store().Save(9)\n}\n",
            ),
            // Constructions of a type named like the queried method.
            (
                "go/site/site.go",
                "package site\n\ntype Site struct{}\n\ntype P struct{}\n\nfunc (p *P) Site() *Site { return &Site{} }\n",
            ),
            // A trailing lambda is a call, not a struct literal.
            (
                "kt/Later.kt",
                "fun <T> later(f: () -> T): T = f()\n\nval x = later { 1 }\n",
            ),
            // A `Received` that is not NSubstitute.
            (
                "cs/Inbox.cs",
                r#"public class Inbox { public Inbox Received(int n) { return this; } public void Clear() {} }
public class Mail { public void Clear() {} }
public class UseInbox {
    void Run(Mail mail) { mail.Received(1).Clear(); }
}
"#,
            ),
        ],
        checks: &[
            Has("Owner.lastName", "owner.getLastName()", "exact: Owner"),
            Has("Owner.lastName", "owner.setLastName(", "exact: Owner"),
            Not("Owner.lastName", "pet.getLastName()", ""),
            Has("Owner.lastName", "return lastName", "access: Owner"),
            Def("Owner.lastName", "getLastName()"),
            Has("Person.email", "person.getEmail()", "exact: Person"),
            Has("Storage.save", "repo.find(1).save(7)", "exact"),
            Has("Storage.save", "svc.repo().store().save(8)", "exact"),
            // `service.go` is not loaded for this query: `Store()` is typed by agreement.
            Has(
                "Storage.Save",
                "svc.Repo().Store().Save(9)",
                "probable: storage.Storage",
            ),
            Has("Site", "return &Site{}", "new"),
            Has("later", "later { 1 }", "direct call"),
            Not("Inbox.Clear", "mail.Received(1).Clear()", ""),
        ],
    },
    Case {
        lang: "csharp-gaps",
        files: &[(
            "A.cs",
            r#"using System;
using System.Collections.Generic;
class Storage {
    public void Save(string s) {}
    public int Count;
    public static Storage Make() { return new Storage(); }
}
class App {
    public event Action<string> Changed;
    void Run(List<string> xs, Storage st) {
        xs.ForEach(st.Save);
        Changed += OnChanged;
        Action<string> a = st.Save;
        Console.WriteLine(st.Count);
    }
    void OnChanged(string s) {}
}
"#,
        )],
        checks: &[
            Has("Storage.Save", "xs.ForEach(st.Save)", "method ref: Storage"),
            Has("Storage.Save", "a = st.Save", "method ref: Storage"),
            Has("App.OnChanged", "Changed += OnChanged", "method ref: App"),
            Has("Storage", "return new Storage()", "exact: new"),
            Not("Count", "st.Count", ""),
        ],
    },
    // C# `: base(..)` / `: this(..)` call the base / own constructor.
    Case {
        lang: "csharp-ctor-initializer",
        files: &[(
            "A.cs",
            r#"class Base {
    public Base(int n) {}
}
class Derived : Base {
    public Derived(int n) : base(n) {}
    public Derived() : this(1) {}
}
"#,
        )],
        checks: &[
            Has("Base.Base", ": base(n)", "exact: new"),
            Has("Derived.Derived", ": this(1)", "exact: new"),
        ],
    },
    // C# target-typed `new(..)` in local, field, property and `return` contexts.
    Case {
        lang: "csharp-target-new",
        files: &[(
            "A.cs",
            r#"using System.Threading.Tasks;
class Storage {
    public Storage() {}
    public Storage(int n) {}
}
class App {
    Storage _f = new(2);
    Storage P { get; } = new(3);
    Storage Make() { return new(4); }
    async Task<Storage> MakeAsync() { return new(5); }
    void Run() { Storage s = new(1); }
}
"#,
        )],
        checks: &[
            Has("Storage.Storage", "new(1)", "exact: new"),
            Has("Storage.Storage", "new(2)", "exact: new"),
            Has("Storage.Storage", "new(3)", "exact: new"),
            Has("Storage.Storage", "new(4)", "exact: new"),
            Has("Storage.Storage", "new(5)", "exact: new"),
        ],
    },
    // C# local functions: a def of their own that still sees the enclosing method's variables.
    Case {
        lang: "csharp-local-function",
        files: &[(
            "A.cs",
            r#"class Storage {
    public void Save(int n) {}
}
class App {
    void Run(Storage p) {
        var q = new Storage();
        int Helper(int k) { p.Save(1); q.Save(2); return k; }
        Helper(3);
    }
}
"#,
        )],
        checks: &[
            Def("App.Helper", "int Helper(int k)"),
            Has("App.Helper", "Helper(3)", "exact: App"),
            Has("Storage.Save", "p.Save(1)", "exact: Storage"),
            Has("Storage.Save", "q.Save(2)", "exact: Storage"),
        ],
    },
    // Found by review: a `params` array's element, `using` aliases of same-named types, a nested
    // type beside its namesake, awaited and plain tasks with extensions for both, a nullable
    // argument, `foreach` over a type with its own enumerator.
    Case {
        lang: "csharp-rules-review",
        files: &[
            (
                "A.cs",
                r#"using System.Threading.Tasks; using System.Collections.Generic;
namespace One { public class Svc { public void Run() {} } }
namespace Two { public class Svc { public void Run() {} } }
namespace App {
    public class Order { public class Line { public void Go() {} } Line L;
        void F(Line a) { a.Go(); } // nested param
        void G() { L.Go(); } // nested field
    }
    public class Item { public void Tag() {} public Task<Item> Get() => null; }
    public class Bag { public Er GetEnumerator() => null; public void Tag() {} }
    public class Er { public Item Current => null; public bool MoveNext() => false; }
    public class S { public void K(int i) {} public void K(object o) {} }
    public static class X { public static void Then(this Item i) {} public static void Then(this Task<Item> t) {} }
}
"#,
            ),
            (
                "B.cs",
                "namespace App { public class Invoice { public class Line { public void Go() {} } } }\n",
            ),
            (
                "C.cs",
                r#"using OneSvc = One.Svc; using TwoSvc = Two.Svc;
namespace App {
    class U {
        OneSvc a; TwoSvc b;
        void A(params Item[] xs) { xs[0].Tag(); } // params element
        void B(params Item[] xs) { foreach (var x in xs) x.Tag(); } // params each
        void C() { a.Run(); } // alias one
        void D() { b.Run(); } // alias two
        void E(Item i) { i.Get().Then(); } // task
        void F(S s, int? n) { s.K(n); } // nullable
        void G(Bag bag) { foreach (var y in bag) y.Tag(); } // own enumerator
    }
}
"#,
            ),
        ],
        checks: &[
            Has("Item.Tag", "// params element", "exact"),
            Has("Item.Tag", "// params each", "exact"),
            Has("One.Svc.Run", "// alias one", "exact"),
            Not("One.Svc.Run", "// alias two", ""),
            Has("Two.Svc.Run", "// alias two", "exact"),
            Not("Two.Svc.Run", "// alias one", ""),
            Has("Order.Line.Go", "// nested param", "exact"),
            Has("Order.Line.Go", "// nested field", "exact"),
            Not("Invoice.Line.Go", "// nested", ""),
            Has("X.Then", "// task", "probable"),
            Has("S.K(object)", "// nullable", "exact"),
            Not("S.K(int)", "// nullable", ""),
            Not("Bag.Tag", "// own enumerator", ""),
        ],
    },
    // C# lambdas: a parameter is its own call's (a second `s` below), a body may be any call, and
    // a sequence is not its element.
    Case {
        lang: "csharp-rules-lambdas",
        files: &[(
            "A.cs",
            r#"using System; using System.Linq; using System.Collections.Generic;
class Wheel { public Wheel Next; public void Tag() {} public void Go() {} }
class Cart { public Wheel Spare; }
class Lot { public List<Cart> Carts; public List<Wheel> All; public Wheel Get(Func<Wheel, bool> f) => null; }
static class Marks { public static void Tag(this IEnumerable<Wheel> ws) {} }
static class Inf { public static R Map<S, R>(S s, Func<S, R> f) { return f(s); } }
class S {
    void A(Lot lot, IEnumerable<Wheel> w) {
        w.Tag(); // param
        lot.Carts.Select(c => c.Spare).Tag(); // projection
        Inf.Map(lot, l => l.Carts.Select(c => c.Spare)).Tag(); // nested
    }
    void B(IEnumerable<Wheel> l) { l.Select(s => s).ToList().ForEach(s => s.Go()); } // same name
    void C(IEnumerable<Wheel> l) { l.Select(s => s.Next).ToList().ForEach(z => z.Go()); } // member
    void D(Lot q) {
        Inf.Map(q, z => z.Get(c => true)).Go(); // body lambda
        Inf.Map(q, z => z.All.Where(c => true).First()).Go(); // body chain
        q.All.Sort((a, b) => { b.Go(); return 0; }); // comparer
    }
}
"#,
        )],
        checks: &[
            Not("Wheel.Tag", "", ""),
            Has("Marks.Tag", "// param", "exact"),
            Has("Marks.Tag", "// projection", "exact"),
            Has("Marks.Tag", "// nested", "exact"),
            Has("Wheel.Go", "// same name", "exact: Wheel (element)"),
            Has("Wheel.Go", "// member", "exact: Wheel (element)"),
            Has("Wheel.Go", "// body lambda", "exact"),
            Has("Wheel.Go", "// body chain", "exact"),
            Has("Wheel.Go", "// comparer", "exact"),
        ],
    },
    // C# calls of VB.NET types: static, through a namespace, on a result.
    Case {
        lang: "csharp-vb-declarations",
        files: &[
            (
                "Pages.vb",
                r#"Namespace Zml
    Public Class Pages
        Public Shared Sub Compile(Optional n As Integer = 0)
        End Sub
        Public Function Next() As Page
            Return Nothing
        End Function
    End Class
    Public Class Page
        Public Sub Show()
        End Sub
    End Class
    Public Class Other
        Public Shared Sub Compile()
        End Sub
        Public Sub Show()
        End Sub
    End Class
End Namespace
"#,
            ),
            (
                "App.cs",
                r#"using Zml;
class App {
    void Run(Pages p) {
        Pages.Compile(1); // simple
        Zml.Pages.Compile(); // dotted
        p.Next().Show(); // result
        Other.Compile(); // other
    }
}
"#,
            ),
        ],
        checks: &[
            Has("Compile", "// simple", "exact: Pages (static)"),
            Has("Compile", "// other", "exact: Other (static)"),
            Has("Pages.Compile", "// simple", "exact: Pages (static)"),
            Has("Pages.Compile", "// dotted", "exact: Pages (static)"),
            Not("Pages.Compile", "// other", ""),
            Has("Page.Show", "// result", "exact"),
            Not("Other.Show", "// result", ""),
        ],
    },
    // C# indexers: `this[int i]` is a def, `obj[i]` calls it.
    Case {
        lang: "csharp-indexer",
        files: &[(
            "A.cs",
            r#"class Grid {
    public int this[int i] { get { return i; } }
}
class App {
    void Run(Grid g, int[] xs) {
        var v = g[1];
        var w = xs[2];
    }
}
"#,
        )],
        checks: &[
            Def("Grid.this", "public int this[int i]"),
            Has("Grid.this", "g[1]", "exact: Grid"),
            Not("Grid.this", "xs[2]", ""),
        ],
    },
    // A receiver typed as an external base (`TextWriter`) is not a call of a repo override;
    // a repo-known base still dispatches through the hierarchy.
    Case {
        lang: "csharp-external-base",
        files: &[(
            "A.cs",
            r#"using System.IO;
class MyWriter : TextWriter {
    public override void Write(char c) {}
}
class RepoBase { public virtual void Save(int n) {} }
class RepoChild : RepoBase { public override void Save(int n) {} }
class App {
    void Run(TextWriter w, MyWriter m, RepoBase b) {
        w.Write('a');
        m.Write('b');
        b.Save(1);
    }
}
"#,
        )],
        checks: &[
            Not("MyWriter.Write", "w.Write('a')", ""),
            Has("MyWriter.Write", "m.Write('b')", "exact: MyWriter"),
            Has("RepoChild.Save", "b.Save(1)", "via hierarchy"),
        ],
    },
    // C# events, delegates, operators, explicit interface members, and `using (..)` / `catch`
    // variables.
    Case {
        lang: "csharp-members-locals",
        files: &[(
            "A.cs",
            r#"using System;
interface IFoo { void Bar(int n); }
class Conn : IFoo {
    public void Open(int n) {}
    void IFoo.Bar(int n) {}
    public delegate void Handler(int x);
    public static Conn operator +(Conn a, Conn b) => a;
}
class Oops : Exception { public void Log(int n) {} }
class App {
    Conn Make() => null;
    void Run() {
        using (var c = Make()) { c.Open(1); }
        using (Conn d = Make()) { d.Open(2); }
        try { } catch (Oops e) { e.Log(3); }
    }
}
"#,
        )],
        checks: &[
            Def("IFoo.Bar", "void IFoo.Bar(int n)"),
            Def("Handler", "type Handler"),
            Def("Conn.op_Addition", "operator +(Conn a, Conn b)"),
            Has("Conn.Open", "c.Open(1)", "exact: Conn"),
            Has("Conn.Open", "d.Open(2)", "exact: Conn"),
            Has("Oops.Log", "e.Log(3)", "exact: Oops"),
        ],
    },
    // C# optional/`params` parameters, named arguments, and overload argument types.
    Case {
        lang: "csharp-overloads",
        files: &[(
            "Overloads.cs",
            r#"using System;
class Storage {
    public void Save(string s) {}
    public void Save(string s, int retries = 2) {}
    public void SaveAll(params string[] names) {}
    public void Log(int level = 0, string msg = "x") {}
}
class Opt {
    public void Send(string text, int retries = 2) {}
}
class NumBox {
    public void Save(int n) {}
}
class App {
    void Run(Storage st, Opt opt, NumBox box, object raw) {
        st.Save("one");
        st.Save("two", 3);
        st.Save(s: "named");
        st.SaveAll("a", "b");
        st.SaveAll();
        st.Log(msg: "hi");
        st.Log(msg: 7);
        st.SaveAll(7);
        opt.Send("hi");
        box.Save("text");
        box.Save(4);
        box.Save((string)raw);
        box.Save((int)raw);
        var cast = (Storage)raw;
        cast.Save("cast");
    }
}
"#,
        )],
        checks: &[
            Has("Storage.Save", "st.Save(\"one\")", "exact: Storage"),
            Has("Storage.Save", "st.Save(\"two\", 3)", "exact: Storage"),
            Has("Storage.Save", "st.Save(s: \"named\")", "exact: Storage"),
            Has("Storage.Save", "cast.Save(\"cast\")", "exact: Storage"),
            Has("Storage.SaveAll", "st.SaveAll()", "exact: Storage"),
            Has(
                "Storage.SaveAll",
                "st.SaveAll(\"a\", \"b\")",
                "exact: Storage",
            ),
            Not("Storage.SaveAll", "st.SaveAll(7)", ""),
            Has("Storage.Log", "st.Log(msg: \"hi\")", "exact: Storage"),
            Not("Storage.Log", "st.Log(msg: 7)", ""),
            Has("Opt.Send", "opt.Send(\"hi\")", "exact: Opt"),
            Has("NumBox.Save", "box.Save(4)", "exact: NumBox"),
            Not("NumBox.Save", "box.Save(\"text\")", ""),
            Not("NumBox.Save", "box.Save((string)raw)", ""),
            Has("NumBox.Save", "box.Save((int)raw)", "NumBox"),
        ],
    },
    Case {
        lang: "ts-gaps",
        files: &[
            (
                "src/storage.ts",
                r#"export class Storage {
  items: string[] = [];
  save(s: string) {}
  static make() { return new Storage(); }
}
export function parseLine(s: string) { return s; }
export const MAX_ITEMS = 10;
export const handler = () => 1;
"#,
            ),
            (
                "src/app.ts",
                r#"import { Storage, parseLine } from './storage';
import { Storage as Store } from './storage';
export class App {
  constructor(private st: Storage) {}
  run(xs: string[]) {
    xs.forEach(this.st.save);
    xs.map(parseLine);
    const f = this.st.save;
    const h = { onSave: this.st.save };
    console.log(this.st.items.length);
    const x = new Store();
    x.save('alias');
  }
}
"#,
            ),
            (
                "src/legacy.js",
                "class Box {}\nfunction make() {\n  return new Box();\n}\n",
            ),
        ],
        checks: &[
            Has(
                "Storage.save",
                "forEach(this.st.save)",
                "method ref: Storage",
            ),
            Has("Storage.save", "f = this.st.save", "method ref: Storage"),
            Has(
                "Storage.save",
                "onSave: this.st.save",
                "method ref: Storage",
            ),
            Has("parseLine", "xs.map(parseLine)", "function ref"),
            Not("items", "this.st.items", ""),
            Has("Storage", "return new Storage()", "exact: new"),
            Has("Box", "return new Box()", "exact: new"),
            Def("src/storage.ts", "const MAX_ITEMS"),
            Def("Store", "type Storage"),
            Has("Store.save", "x.save('alias')", "exact: Storage"),
        ],
    },
    Case {
        lang: "go-gaps",
        files: &[
            ("go.mod", "module example.com/app\n"),
            (
                "handlers/h.go",
                "package handlers\n\ntype Handler struct{ Name string }\n\nfunc (h *Handler) GetLatestScan() {}\n\nfunc List() {}\n",
            ),
            (
                "main.go",
                r#"package main

import (
	"example.com/app/handlers"
	"github.com/charmbracelet/bubbles/progress"
)

const MaxItems = 10

var defaultName = "x"

type Model struct {
	bar progress.Model
}

type Holder struct {
	view progress.Model
	own  Model
}

type Viewer interface {
	View() string
	Close(code int) error
}

type Router struct{}

func (r *Router) Get(p string, f func()) {}

func (m Model) View() string { return m.bar.View() }

func mk() *Model { return &Model{} }

func run(r *Router, h *handlers.Handler, v Viewer) {
	r.Get("/scans/latest", h.GetLatestScan)
	r.Get("/list", handlers.List)
	f := h.GetLatestScan
	_ = f
	println(h.Name)
	v.Close(1)
}
"#,
            ),
        ],
        checks: &[
            Has(
                "Handler.GetLatestScan",
                "\"/scans/latest\", h.GetLatestScan",
                "method ref",
            ),
            Has(
                "Handler.GetLatestScan",
                "f := h.GetLatestScan",
                "method ref",
            ),
            Has("List", "handlers.List", "function ref: handlers"),
            Not("Name", "h.Name", ""),
            Def("Viewer.Close", "Close(code int) error"),
            Has("Viewer.Close", "v.Close(1)", "exact: Viewer"),
            Not("Model.View", "m.bar.View()", ""),
            Not("Model", "view progress.Model", ""),
            Has("Model", "own  Model", "field"),
            Has("Model", "return &Model{}", "exact"),
            Def("main.go", "const MaxItems"),
            Def("main.go", "var defaultName"),
        ],
    },
    Case {
        lang: "constructors-and-constants",
        files: &[
            (
                "d.cpp",
                "class Storage {};\nStorage* make() {\n  return new Storage();\n}\n",
            ),
            (
                "l.scala",
                "class Storage\nobject M {\n  def make(): Any = new Storage()\n}\n",
            ),
            (
                "c.php",
                "<?php\nconst MAX = 3;\nclass Storage {}\nfunction make(): object {\n  return new Storage();\n}\n",
            ),
            (
                "a.rs",
                "pub const MAX: usize = 3;\nstatic NAME: &str = \"x\";\npub fn f() {}\n",
            ),
            ("p.py", "MAX = 3\nname: str = \"x\"\ndef f():\n    pass\n"),
            (
                "x.c",
                "#define LIMIT 3\nstatic const int CAP = 4;\nint counter = 0;\nvoid f(void) {}\n",
            ),
            ("g.kt", "val MAX = 3\nconst val LIMIT = 4\nfun f() {}\n"),
        ],
        checks: &[
            Has("Storage", "return new Storage();", "exact: new"),
            Has("Storage", "new Storage()", "in `M.make`"),
            Def("a.rs", "pub const MAX"),
            Def("a.rs", "static NAME"),
            Def("p.py", "MAX = 3"),
            Def("x.c", "#define LIMIT 3"),
            Def("x.c", "int counter = 0"),
            Def("c.php", "const MAX = 3"),
            Def("g.kt", "const val LIMIT"),
        ],
    },
    // Modern .NET: extension methods called from files that never name their static class,
    // and top-level statements (`Program.cs`, with a UTF-8 BOM) whose locals need a scope.
    Case {
        lang: "csharp-modern",
        files: &[
            (
                "Extensions.cs",
                r#"public static class Extensions
{
    public static Svc MapDefaults(this Svc svc) => svc;
}
"#,
            ),
            ("Svc.cs", "public class Svc { public void Run() {} }\n"),
            // Other languages never call a C# extension method.
            (
                "app.js",
                "import { Extensions } from \"./ext\";\nfunction f(x) {\n  x.MapDefaults();\n}\n",
            ),
            (
                "Program.cs",
                "\u{feff}var svc = new Svc();\nsvc.MapDefaults();\nsvc.Run();\napp.MapGet(\"/\", (Svc s) => s.Run());\n",
            ),
        ],
        checks: &[
            Has(
                "Extensions.MapDefaults",
                "svc.MapDefaults()",
                "extension on Svc",
            ),
            Not("Extensions.MapDefaults", "x.MapDefaults()", ""),
            Has("Svc.Run", "svc.Run()", "exact: Svc"),
            Has("Svc.Run", "s.Run()", "exact: Svc"),
        ],
    },
    // Angular inline `template:`/`styles:`, selector and pipe names, plain member reads, class
    // toggles, and SCSS `:nth-child(n + 3)` that used to swallow the rest of the file.
    Case {
        lang: "angular-inline-template",
        files: &[
            (
                "src/app/list.component.ts",
                r#"import { Component, Input } from '@angular/core';
@Component({
  selector: 'app-list',
  template: `
    @for (item of items; track item.id) {
      <li [class.active]="item.id === picked" (click)="pick(item)">{{ item.name | shout }}</li>
    }
    @if (showAll) { <b>all</b> }
  `,
  styles: `
    .active { color: red; }
  `,
})
export class ListComponent {
  @Input() items: any[] = [];
  item: any = null;
  picked = 0;
  showAll = false;
  pick(item: any) { this.picked = item.id; }
}
"#,
            ),
            (
                "src/app/shout.pipe.ts",
                "import { Pipe } from '@angular/core';\n@Pipe({ name: 'shout' })\nexport class ShoutPipe {\n  transform(v: string) { return v; }\n}\n",
            ),
            (
                "src/app/page.component.html",
                "<app-list [items]=\"rows\" [ngClass]=\"{ wide: showAll }\"></app-list>\n",
            ),
            (
                "src/app/page.scss",
                ".grid {\n  > .cell:nth-child(n + 2),\n  > .cell:nth-child(n + 3) { color: red; }\n}\n.after { color: blue; }\n",
            ),
        ],
        checks: &[
            Has("ListComponent.pick", "pick(item)", "exact: ListComponent"),
            Has(
                "ListComponent.showAll",
                "@if (showAll)",
                "exact: ListComponent",
            ),
            Has(
                "ListComponent.items",
                "item of items",
                "exact: ListComponent",
            ),
            // The `@for` loop variable is a template local, not the `item` field.
            Not("ListComponent.item", "item.name", ""),
            Def("app-list", "ListComponent"),
            Has("app-list", "<app-list", "direct call"),
            Def("shout", "ShoutPipe"),
            Has("shout", "item.name | shout", "direct call"),
            Def(".active", "list.component.ts"),
            Has(".active", "[class.active]", "direct call"),
            Has(".wide", "wide: showAll", "direct call"),
            Def(".after", "page.scss"),
        ],
    },
    // Vue `<script setup>` consts read in the template; Svelte text blocks and 5.x handlers.
    Case {
        lang: "vue-svelte-template",
        files: &[
            (
                "src/Total.vue",
                "<template>\n  <p v-if=\"total\">{{ total }}</p>\n</template>\n<script setup lang=\"ts\">\nimport { computed } from 'vue'\nconst total = computed(() => 1)\n</script>\n",
            ),
            (
                "src/Counter.svelte",
                "<script>\n  let items = [];\n  function inc() {}\n</script>\n<button onclick={inc}>+</button>\n{#each items as item}<i>{item}</i>{/each}\n",
            ),
        ],
        checks: &[
            Def("total", "computed"),
            Has("total", "v-if=\"total\"", "direct call"),
            Has("inc", "onclick={inc}", "direct call"),
            Has("items", "#each items as item", "direct call"),
        ],
    },
    Case {
        lang: "csharp-lambda-callbacks",
        files: &[
            (
                "src/Lib/Config.cs",
                "namespace Lib;\npublic class Config { public Config Register(int n) { return this; } }\npublic class Other { public Other Register(int n) { return this; } }\n",
            ),
            (
                "src/Lib/LibServiceCollectionExtensions.cs",
                r#"using System;
using System.Linq.Expressions;
namespace Lib;
public static class LibServiceCollectionExtensions {
    public static IServiceCollection AddLib(this IServiceCollection services, Action<Config> configure) { return services; }
    public static IServiceCollection AddLib(this IServiceCollection services, Config config) { return services; }
    public static void Pick(this IServiceCollection services, Func<int, Other, bool> f) {}
    public static void Filter(this IServiceCollection services, Expression<Func<Config, bool>> f) {}
    public static void Setup(this IServiceCollection services, Action<Config> f) {}
}
"#,
            ),
            (
                "tests/LibTests.cs",
                r#"using System;
using Lib;
public class LibTests {
    void Run(IServiceCollection services) {
        var sc = new ServiceCollection();
        sc.AddLib(cfg => cfg.Register(1));
        services.AddLib(cfg => { cfg.Register(2); });
        services.Pick((n, o) => o.Register(3) != null);
        services.Filter(c => c.Register(4) != null);
        unknown.AddLib(cfg => cfg.Register(5));
        Use(c => c.Register(6));
        new Mock<Other>().Setup(m => m.Register(7));
    }
    void Use(Action<Config> f) {}
}
"#,
            ),
        ],
        checks: &[
            Has("Config.Register", "cfg.Register(1)", "callback of AddLib()"),
            Has("Config.Register", "cfg.Register(2)", "callback of AddLib()"),
            Has("Other.Register", "o.Register(3)", "callback of Pick()"),
            Not("Config.Register", "o.Register(3)", ""),
            Has("Config.Register", "c.Register(4)", "callback of Filter()"),
            Not("Config.Register", "cfg.Register(5)", "exact"),
            Has("Config.Register", "c.Register(6)", "callback of Use()"),
            Not("Config.Register", "m.Register(7)", "callback"),
        ],
    },
    Case {
        lang: "csharp-dictionaries-mocks",
        files: &[
            ("tests/GlobalUsings.cs", "global using NSubstitute;\n"),
            (
                "src/Hooks.cs",
                r#"using System.Collections.Concurrent;
using System.Collections.Generic;
public class Sub { public void Notify(int n) {} }
public class Handler { public void Handle(int n) {} }
public interface IRepo { void Delete(int n); }
public static class Fluent { public static T Touch<T>(this T x, int n) { return x; } }
public class Hooks {
    private readonly ConcurrentDictionary<Sub, object?> _subs = new();
    void Run(Dictionary<string, Handler> handlers, IServiceProvider sp, Sub s2) {
        foreach (var s in _subs) { s.Key.Notify(1); }
        foreach (var kv in handlers) kv.Value.Handle(2);
        handlers["a"].Handle(3);
        foreach (var h in sp.GetKeyedServices<Handler>("k")) h.Handle(4);
        foreach (var kv2 in handlers) kv2.Key.Handle(6);
        s2.Touch(1).Notify(7);
    }
}
"#,
            ),
            (
                "tests/HooksTests.cs",
                "public class HooksTests {\n    void Run() {\n        var repo = Substitute.For<IRepo>();\n        repo.Received(1).Delete(5);\n    }\n}\n",
            ),
        ],
        checks: &[
            Has("Sub.Notify", "s.Key.Notify(1)", "exact: Sub"),
            Has("Handler.Handle", "kv.Value.Handle(2)", "exact: Handler"),
            Has(
                "Handler.Handle",
                "handlers[\"a\"].Handle(3)",
                "exact: Handler",
            ),
            Has("Handler.Handle", "h.Handle(4)", "exact: Handler"),
            Not("Handler.Handle", "kv2.Key.Handle(6)", ""),
            Has("IRepo.Delete", "repo.Received(1).Delete(5)", "exact: IRepo"),
            Has("Sub.Notify", "s2.Touch(1).Notify(7)", "exact: Sub"),
        ],
    },
    // `out` arguments bind locals; initializers and `this` receivers parse with the real
    // tree-sitter-c-sharp kinds.
    Case {
        lang: "csharp-out-var",
        files: &[(
            "Svc.cs",
            r#"public class Foo { public void Bar(int n) {} }
public class Svc {
    Foo f;
    Foo P { get; } = new();
    void Make(out Foo f) { f = new Foo(); }
    void Run() {
        Make(out var a);
        a.Bar(1);
        Make(out Foo b);
        b.Bar(2);
        Foo c = new();
        c.Bar(3);
        this.f.Bar(4);
        P.Bar(5);
        this.Run2();
    }
    void Run2() {}
    bool TryGet(string k, out Foo f) { f = null; return true; }
    bool Pick(string k, out Foo f) { f = null; return true; }
    bool Pick(int k, out Svc s) { s = null; return true; }
    void Guard() {
        if (!TryGet("k", out var g)) return;
        g.Bar(6);
        Pick(1, out var h);
        h.Bar(7);
    }
}
"#,
        )],
        checks: &[
            Has("Foo.Bar", "a.Bar(1)", "exact: Foo (out of Make())"),
            Has("Foo.Bar", "g.Bar(6)", "exact: Foo (out of TryGet())"),
            Not("Foo.Bar", "h.Bar(7)", "exact"),
            Has("Foo.Bar", "b.Bar(2)", "exact: Foo"),
            Has("Foo.Bar", "c.Bar(3)", "exact: Foo"),
            Has("Foo.Bar", "this.f.Bar(4)", "exact: Foo"),
            Has("Foo.Bar", "P.Bar(5)", "exact: Foo"),
            Has("Svc.Run2", "this.Run2()", "exact: Svc"),
        ],
    },
    // `catch` variables (a multi-catch stays untyped) and `this(..)` / `super(..)` constructions.
    Case {
        lang: "java-catch-ctor",
        files: &[(
            "App.java",
            r#"class Err extends Exception { void boom(int n) {} }
class Err2 extends Exception { void boom(int n) {} }
class Base { Base(int n) {} }
class Kid extends Base {
    Kid() { this(1); }
    Kid(int n) { super(n); }
    void run() {
        try { } catch (Err e) { e.boom(1); }
        try { } catch (Err | Err2 m) { m.boom(2); }
    }
}
"#,
        )],
        checks: &[
            Has("Err.boom", "e.boom(1)", "exact: Err"),
            Not("Err.boom", "m.boom(2)", "exact"),
            Has("Base.Base", "super(n)", "exact"),
            Has("Kid.Kid", "this(1)", "exact"),
        ],
    },
    // Generators and overload signatures are definitions.
    Case {
        lang: "typescript-generators",
        files: &[(
            "src/a.ts",
            r#"export function* gen() { yield 1; }
export async function* agen() { yield 2; }
export class K { *items() { yield 3; } async *aitems() { yield 4; } }
export function over(a: string): void;
export function over(a: number): void;
export function over(a: any) {}
export class M { m(a: string): void; m(a: number): void; m(a: any) {} }
"#,
        )],
        checks: &[
            Def("gen", "function* gen()"),
            Def("agen", "async function* agen()"),
            Def("K.items", "*items()"),
            Def("over", "over(a: string): void;"),
            Def("over", "over(a: number): void;"),
            Def("M.m", "m(a: number): void"),
        ],
    },
    // Stylesheet dialects: SCSS modules and placeholders, indented Sass, Less vars and mixins.
    Case {
        lang: "scss-sass-less",
        files: &[
            (
                "styles/_tokens.scss",
                "$primary: #333;\n@mixin flex-center($dir: row) { display: flex; }\n@function rem($px) { @return $px / 16 * 1rem; }\n%btn-base { padding: 0; }\n@keyframes fade-in { from { opacity: 0; } }\n",
            ),
            (
                "styles/main.scss",
                "@use 'tokens' as t;\n.btn {\n  @extend %btn-base;\n  color: t.$primary;\n  margin: t.rem(8px);\n  @include t.flex-center(column);\n  animation: fade-in 1s;\n  background: url(//cdn.x/a.png);\n  &-primary { color: red; }\n  .inner { color: blue; }\n}\n",
            ),
            (
                "styles/_vars.sass",
                "$accent: #0af\n=sass-mixin($x)\n  color: $x\n",
            ),
            (
                "styles/card.sass",
                "@use 'vars' as v\n.sass-card\n  color: v.$accent\n  +sass-mixin(red)\n  .sass-inner\n    margin: 0\n",
            ),
            (
                "styles/vars.less",
                "@less-primary: #428bca;\n.bordered(@width: 2px) { border: @width solid black; }\n.rounded { border-radius: 4px; }\n.args(@a; @b: 2px) { width: @a; }\n",
            ),
            (
                "styles/main.less",
                ".less-card {\n  color: @less-primary;\n  .bordered(4px);\n  &:extend(.rounded all);\n  .less-inner { margin: 0; }\n}\n",
            ),
        ],
        checks: &[
            Has("$primary", "color: t.$primary", "exact: t (static)"),
            Has("flex-center", "@include t.flex-center", "exact: t (static)"),
            Has("rem", "t.rem(8px)", "exact: t (static)"),
            Def("%btn-base", "_tokens.scss"),
            Has("%btn-base", "@extend %btn-base", "direct call"),
            Has("fade-in", "animation: fade-in", "direct call"),
            Def(".btn-primary", "main.scss"),
            Def(".inner", ".btn .inner"),
            Def(".sass-card", "card.sass"),
            Def(".sass-inner", ".sass-card .sass-inner"),
            Def("sass-mixin", "_vars.sass"),
            Has("sass-mixin", "+sass-mixin(red)", "direct call"),
            Has("$accent", "color: v.$accent", "exact: v (static)"),
            Def("@less-primary", "vars.less"),
            Has("@less-primary", "color: @less-primary", "direct call"),
            Has(".bordered", ".bordered(4px)", "direct call"),
            Has(".rounded", "&:extend(.rounded all)", "direct call"),
            Def(".less-inner", ".less-card .less-inner"),
            Def(".args", "vars.less"),
        ],
    },
    // Svelte brace values with `>`/spaces, JSX component tags and CSS-module reads.
    Case {
        lang: "svelte-jsx-web",
        files: &[
            (
                "src/Bump.svelte",
                "<script>\n  function bump(n) {}\n</script>\n<p>{'{'}</p>\n<button on:click={() => bump(1)} class:big={n > 2} data-testid=\"sv-bump\">+</button>\n",
            ),
            ("src/Button.module.css", ".primaryBtn { color: red; }\n"),
            (
                "src/Button.tsx",
                "import styles from './Button.module.css';\nexport function Button() {\n  return <button className={styles.primaryBtn}>a</button>;\n}\n",
            ),
            (
                "src/Page.jsx",
                "import { Button } from './Button';\nexport const Page = () => <section><Button /></section>;\n",
            ),
        ],
        checks: &[
            Has("bump", "bump(1)", "direct call"),
            Def("sv-bump", "Bump.svelte"),
            Has("Button", "<Button />", "exact"),
            Has(".primaryBtn", "styles.primaryBtn", "selector/string"),
        ],
    },
    // Parent template bindings reach the child's `@Input`/`@Output` and signal `input()`/`output()`.
    Case {
        lang: "angular-child-bindings",
        files: &[
            (
                "src/app/child.component.ts",
                "import { Component, Input, Output, EventEmitter, input, output } from '@angular/core';\n@Component({ selector: 'app-child', template: '<b></b>' })\nexport class ChildComponent {\n  @Input() item: any;\n  @Output() saved = new EventEmitter<number>();\n  label = input<string>('');\n  closed = output<void>();\n}\n",
            ),
            (
                "src/app/parent.component.html",
                "<app-child\n  [item]=\"x\"\n  (saved)=\"onSave($event)\"\n  [label]=\"'a'\"\n  (closed)=\"onClose()\"></app-child>\n<gov-button (gov-click)=\"t()\" [size]=\"s\"></gov-button>\n",
            ),
        ],
        checks: &[
            Has(
                "ChildComponent.item",
                "[item]=\"x\"",
                "exact: ChildComponent (<app-child>)",
            ),
            Has("ChildComponent.saved", "(saved)=", "exact: ChildComponent"),
            Has("ChildComponent.label", "[label]=", "exact: ChildComponent"),
            Has(
                "ChildComponent.closed",
                "(closed)=",
                "exact: ChildComponent",
            ),
            Not("ChildComponent.item", "(saved)=", ""),
            // An outside web component: its DOM event stays findable, its props are not ours.
            Has("gov-click", "(gov-click)", "direct call"),
            Not("size", "[size]", ""),
        ],
    },
    // Vue/Svelte single-file components: the file is the def, props and emits are members.
    Case {
        lang: "vue-svelte-sfc",
        files: &[
            (
                "src/UserCard.vue",
                "<template>\n  <div>{{ title }}</div>\n</template>\n<script setup lang=\"ts\">\nconst props = defineProps<{ title: string; count?: number }>()\nconst emit = defineEmits<{ (e: 'save'): void; (e: 'remove', id: number): void }>()\n</script>\n",
            ),
            (
                "src/OldCard.vue",
                "<template><i>{{ name }}</i></template>\n<script setup>\ndefineProps({ name: String, size: { type: Number } })\ndefineEmits(['pick'])\n</script>\n",
            ),
            (
                "src/App.vue",
                "<template>\n  <UserCard :title=\"t\" @save=\"onSave\" />\n  <user-card :count=\"1\" @remove=\"onRemove\" />\n  <OldCard :name=\"n\" @pick=\"onPick\" />\n  <el-button :type=\"t\" />\n</template>\n<script setup lang=\"ts\">\nimport UserCard from './UserCard.vue'\nimport OldCard from './OldCard.vue'\n</script>\n",
            ),
            (
                "src/Badge.svelte",
                "<script>\n  let { title, onSave } = $props();\n</script>\n<b>{title}</b>\n",
            ),
            (
                "src/Old.svelte",
                "<script>\n  export let label;\n</script>\n",
            ),
            (
                "src/Page.svelte",
                "<script>\n  import Badge from './Badge.svelte';\n  import Old from './Old.svelte';\n</script>\n<Badge onSave={save} />\n<Old label=\"y\" />\n",
            ),
        ],
        checks: &[
            Def("UserCard", "UserCard.vue"),
            Def("user-card", "UserCard.vue"),
            Has("UserCard", "<user-card", "direct call"),
            Def("title", "title: string"),
            Has("title", ":title=\"t\"", "exact: UserCard"),
            Def("UserCard.count", "count?: number"),
            Has("UserCard.count", ":count=\"1\"", "exact: UserCard"),
            Def("save", "(e: 'save')"),
            Has("save", "@save=", "exact: UserCard"),
            Has("remove", "@remove=", "exact: UserCard"),
            Def("size", "OldCard.vue"),
            Has("name", ":name=\"n\"", "exact: OldCard"),
            Def("pick", "OldCard.vue"),
            Has("pick", "@pick=", "exact: OldCard"),
            Def("Badge", "Badge.svelte"),
            Def("onSave", "[Badge]"),
            Has("onSave", "onSave={save}", "exact: Badge"),
            Has("label", "<Old label", "exact: Old"),
            Not("type", ":type", ""),
        ],
    },
    // Sass modules: `@use 'x' as ns` imports `_x.scss`, so `ns.$gap` is not the `_y.scss` one.
    Case {
        lang: "scss-use-imports",
        files: &[
            ("styles/_x.scss", "$gap: 4px;\n@mixin pad { margin: 0; }\n"),
            (
                "styles/_y.scss",
                "$gap: 9px;\n@mixin pad { margin: 1px; }\n",
            ),
            (
                "styles/main.scss",
                "@use 'x' as ns;\n.a {\n  margin: ns.$gap;\n  @include ns.pad;\n}\n",
            ),
            (
                "styles/cdn.scss",
                ".cdn { background: url(//cdn.x/a.png); animation: cdn-spin 1s; }\n@keyframes cdn-spin { to { opacity: 1; } }\n",
            ),
        ],
        checks: &[
            Def("ns.$gap", "_x.scss"),
            Has("ns.$gap", "margin: ns.$gap", "exact: ns"),
            Has("ns.pad", "@include ns.pad", "exact: ns"),
            // `//` after `url(` is no line comment.
            Has("cdn-spin", "animation: cdn-spin", "direct call"),
        ],
    },
    // JSX test hooks are defs, found from tests by id; animation keywords are no keyframes uses.
    Case {
        lang: "jsx-hooks-css-animation",
        files: &[
            (
                "src/Login.tsx",
                "export function Login() {\n  return <form data-testid=\"login\"><button data-cy=\"submit-btn\">x</button></form>;\n}\n",
            ),
            (
                "src/Login.test.tsx",
                "it('logs in', () => {\n  screen.getByTestId('login');\n  cy.get('[data-cy=submit-btn]');\n  fetch('/api/login');\n});\n",
            ),
            (
                "src/a.css",
                "@keyframes spin { to { opacity: 1; } }\n.x { animation: spin 1s ease infinite alternate both; }\n",
            ),
            (
                "src/b.ts",
                "export function ease() {}\nexport function infinite() {}\n",
            ),
        ],
        checks: &[
            Def("login", "Login.tsx"),
            Has("login", "getByTestId('login')", "selector/string"),
            Not("login", "/api/login", ""),
            Def("submit-btn", "Login.tsx"),
            Has("submit-btn", "[data-cy=submit-btn]", "selector/string"),
            Has("spin", "animation: spin", "direct call"),
            Not("ease", "animation: spin", ""),
            Not("infinite", "animation: spin", ""),
        ],
    },
    // Indented Sass statements spanning lines inside `(` ... `)`.
    Case {
        lang: "sass-multiline",
        files: &[(
            "a.sass",
            "$breakpoints: (\n  small: 576px,\n  large: 992px\n)\n=m($a,\n  $b)\n  color: $a\n.after-mixin\n  +m(1,\n    2)\n  .inner-x\n    margin: 0\n//\n  see (docs\n.after-note\n  .note-inner\n    margin: 0\n",
        )],
        checks: &[
            Def("$breakpoints", "large: 992px )"),
            Def("m", "@mixin m($a, $b)"),
            Def(".inner-x", ".after-mixin .inner-x"),
            // An unclosed `(` in a comment does not continue into the rules after it.
            Def(".note-inner", ".after-note .note-inner"),
        ],
    },
    Case {
        lang: "python-except-as",
        files: &[(
            "app.py",
            r#"class Err(Exception):
    def boom(self):
        pass


class Err2(Exception):
    def boom(self):
        pass


def run():
    try:
        raise Err()
    except Err as e:
        e.boom()
    except Err2 as d:
        d.boom()


if __name__ == "__main__":
    run()
"#,
        )],
        checks: &[
            Has("Err.boom", "e.boom()", "Err"),
            Not("Err.boom", "d.boom()", "Err2"),
            Def("Err.boom", "boom"),
        ],
    },
    Case {
        lang: "python-list-element",
        files: &[(
            "app.py",
            r#"class Order:
    def ship(self):
        pass


class Other:
    def ship(self):
        pass


def run(orders: list[Order], d: Other):
    for o in orders:
        o.ship()
    d.ship()


if __name__ == "__main__":
    run([Order()], Other())
"#,
        )],
        checks: &[
            Has("Order.ship", "o.ship()", "Order"),
            Not("Order.ship", "d.ship()", "Other"),
            Def("Order.ship", "ship"),
        ],
    },
    Case {
        lang: "go-type-alias",
        files: &[(
            "main.go",
            r#"package main

type Order struct{}

func (Order) Ship() {}

type Other struct{}

func (Other) Ship() {}

type A = Order

func main() {
    var a A
    a.Ship()
    var d Other
    d.Ship()
}
"#,
        )],
        checks: &[
            Has("Order.Ship", "a.Ship()", "Order"),
            Not("Order.Ship", "d.Ship()", "Other"),
            Def("Order.Ship", "Ship"),
        ],
    },
    Case {
        lang: "rust-type-alias",
        files: &[(
            "app.rs",
            r#"pub struct Order {}

impl Order {
    pub fn ship(&self) {}
}

pub struct Other {}

impl Other {
    pub fn ship(&self) {}
}

type A = Order;

pub fn run() {
    let a: A = Order {};
    a.ship();
    let d = Other {};
    d.ship();
}
"#,
        )],
        checks: &[
            Has("Order.ship", "a.ship()", "Order"),
            Not("Order.ship", "d.ship()", "Other"),
            Def("Order.ship", "ship"),
        ],
    },
    Case {
        lang: "kotlin-typealias",
        files: &[(
            "app.kt",
            r#"class Order {
    fun ship() {}
}

class Other {
    fun ship() {}
}

typealias A = Order

fun run() {
    val a: A = Order()
    a.ship()
    val d = Other()
    d.ship()
}
"#,
        )],
        checks: &[
            Has("Order.ship", "a.ship()", "Order"),
            Not("Order.ship", "d.ship()", "Other"),
            Def("Order.ship", "ship"),
        ],
    },
    Case {
        lang: "swift-typealias",
        files: &[(
            "app.swift",
            r#"class Order {
    func ship() {}
}

class Other {
    func ship() {}
}

typealias A = Order

func run() {
    var a: A = Order()
    a.ship()
    let d = Other()
    d.ship()
}
"#,
        )],
        checks: &[
            Has("Order.ship", "a.ship()", "Order"),
            Not("Order.ship", "d.ship()", "Other"),
            Def("Order.ship", "ship"),
        ],
    },
    Case {
        lang: "java-annotation-element",
        files: &[(
            "App.java",
            r#"import java.lang.annotation.*;

@Retention(RetentionPolicy.RUNTIME)
@interface Marker {
    String value();
}

@Retention(RetentionPolicy.RUNTIME)
@interface Other {
    String value();
}

@Marker(value = "x") class A {}

@Other(value = "y") class B {}
"#,
        )],
        checks: &[
            Has("Marker.value", "@Marker(value", "Marker"),
            Not("Marker.value", "@Other(value", "Other"),
            Def("Marker.value", "value"),
        ],
    },
    Case {
        lang: "cpp-catch-binding",
        files: &[(
            "main.cpp",
            r#"struct Err {
    void boom() {}
};

struct Err2 {
    void boom() {}
};

void run() {
    try {
        throw Err{};
    } catch (Err& e) {
        e.boom();
    } catch (Err2& d) {
        d.boom();
    }
}

int main() {
    run();
    return 0;
}
"#,
        )],
        checks: &[
            Has("Err.boom", "e.boom()", "Err"),
            Not("Err.boom", "d.boom()", "Err2"),
            Def("Err.boom", "boom"),
        ],
    },
    Case {
        lang: "php-catch-binding",
        files: &[(
            "app.php",
            r#"<?php
class Err extends Exception {
    public function boom() {}
}

class Err2 extends Exception {
    public function boom() {}
}

function run() {
    try {
        throw new Err();
    } catch (Err $e) {
        $e->boom();
    } catch (Err2 $d) {
        $d->boom();
    }
}
"#,
        )],
        checks: &[
            Has("Err.boom", "$e->boom()", "Err"),
            Not("Err.boom", "$d->boom()", "Err2"),
            Def("Err.boom", "boom"),
        ],
    },
    Case {
        lang: "php-trait-use",
        files: &[(
            "app.php",
            r#"<?php
trait T {
    function tt() {}
}

class Order {
    use T;
    function go() {
        $this->tt();
    }
}

class Other {
    function tt() {}
    function go2() {
        $this->tt();
    }
}
"#,
        )],
        checks: &[
            Has("T.tt", "$this->tt();", "Order via hierarchy"),
            Def("T.tt", "tt"),
        ],
    },
    Case {
        lang: "dart-new-expression",
        files: &[(
            "app.dart",
            r#"class Order {
  void ship() {}
}

class Other {
  void ship() {}
}

void run() {
  var o = new Order();
  o.ship();
  var d = Other();
  d.ship();
}
"#,
        )],
        checks: &[
            Has("Order.ship", "o.ship()", "Order"),
            Not("Order.ship", "d.ship()", "Other"),
            Def("Order.ship", "ship"),
        ],
    },
    Case {
        lang: "dart-mixin-def",
        files: &[(
            "app.dart",
            r#"mixin M {
  void ship() {}
}

class Order with M {}

class Other {
  void ship() {}
}

void run() {
  var o = Order();
  o.ship();
  var d = Other();
  d.ship();
}
"#,
        )],
        checks: &[
            Has("M.ship", "o.ship()", "exact: Order"),
            Not("M.ship", "d.ship()", "Other"),
            Def("M.ship", "ship"),
        ],
    },
    Case {
        lang: "dart-gap-mixin",
        files: &[(
            "app.dart",
            r#"mixin M {
  void ship() {}
}
class Base {
  void ship() {}
}
class Order extends Base with M {}
class Other {
  void ship() {}
}
void run() {
  var o = Order();
  o.ship();
  var d = Other();
  d.ship();
}
"#,
        )],
        checks: &[
            Has("M.ship", "o.ship()", "exact: Order"),
            Has("Base.ship", "o.ship()", "hierarchy: Order via hierarchy"),
            Not("M.ship", "d.ship()", ""),
        ],
    },
    Case {
        lang: "dart-gap-prefix",
        files: &[
            (
                "util.dart",
                r#"class Store {
  void save() {}
}
void helper([int n = 0]) {}
"#,
            ),
            ("other.dart", "void helper([int n = 0]) {}\n"),
            (
                "main.dart",
                r#"import 'util.dart' as u;
import 'other.dart';
void main() {
  u.Store().save();
  final s = u.Store();
  s.save();
  u.helper(1);
  helper(2);
}
"#,
            ),
        ],
        checks: &[
            Has("Store.save", "u.Store().save()", "exact: Store"),
            Has("Store.save", "s.save()", "exact: Store"),
            Has("util.dart helper", "u.helper(1)", "exact"),
            Not("util.dart helper", "helper(2)", ""),
            Has("other.dart helper", "helper(2)", "exact"),
            Not("other.dart helper", "u.helper(1)", ""),
        ],
    },
    Case {
        lang: "dart-gap-twins",
        files: &[
            ("a.dart", "class Repo {\n  void save() {}\n}\n"),
            ("b.dart", "class Repo {\n  void save() {}\n}\n"),
            (
                "use_a.dart",
                "import 'a.dart';\nvoid useA() {\n  final r = Repo();\n  r.save();\n}\n",
            ),
            (
                "main.dart",
                "import 'b.dart';\nvoid main() {\n  final q = Repo();\n  q.save();\n}\n",
            ),
        ],
        checks: &[
            Has("a.Repo.save", "r.save()", "exact: a.Repo"),
            Not("a.Repo.save", "q.save()", ""),
            Has("b.Repo.save", "q.save()", "exact: b.Repo"),
            Not("b.Repo.save", "r.save()", ""),
        ],
    },
    Case {
        lang: "dart-gap-package",
        files: &[
            ("pubspec.yaml", "name: app\n"),
            ("lib/src/store.dart", "class Store {\n  void save() {}\n}\n"),
            ("lib/app.dart", "export 'src/store.dart';\n"),
            ("lib/other.dart", "class Store {\n  void save() {}\n}\n"),
            (
                "bin/main.dart",
                "import 'package:app/app.dart';\nvoid main() {\n  final s = Store();\n  s.save();\n}\n",
            ),
        ],
        checks: &[
            Has("store.Store.save", "s.save()", "exact"),
            Not("other.Store.save", "s.save()", ""),
        ],
    },
    Case {
        lang: "dart-gap-extension",
        files: &[(
            "app.dart",
            r#"class Order {
  void ship() {}
}
class Other {
  void label() {}
}
extension Fmt on Order {
  void label() {}
}
void main() {
  final o = Order();
  o.label();
  final p = Other();
  p.label();
}
"#,
        )],
        checks: &[
            Has("Fmt.label", "o.label()", "exact: Order"),
            Not("Fmt.label", "p.label()", ""),
            Not("Other.label", "o.label()", ""),
        ],
    },
    Case {
        lang: "dart-gap-middle-override",
        files: &[(
            "app.dart",
            r#"class A {
  void run() {}
}
class B extends A {
  @override
  void run() {}
}
class C extends B {}
class D extends A {}
void main() {
  final c = C();
  c.run();
  final d = D();
  d.run();
}
"#,
        )],
        checks: &[
            Has("A.run", "c.run()", "hierarchy: C via hierarchy"),
            Has("A.run", "d.run()", "exact: D"),
            Has("B.run", "c.run()", "exact: C"),
            Not("B.run", "d.run()", ""),
        ],
    },
    Case {
        lang: "dart-enhanced-enum-method",
        files: &[(
            "app.dart",
            r#"enum Color {
  red;
  void paint() {}
}

class Other {
  void paint() {}
}

void run() {
  Color.red.paint();
  var d = Other();
  d.paint();
}
"#,
        )],
        checks: &[
            Has("Color.paint", "Color.red.paint()", "Color"),
            Not("Color.paint", "d.paint()", "Other"),
            Def("Color.paint", "paint"),
        ],
    },
    Case {
        lang: "dart-null-aware",
        files: &[(
            "app.dart",
            r#"class Order {
  void ship() {}
}

class Other {
  void ship() {}
}

void run() {
  Order? f = Order();
  f?.ship();
  var d = Other();
  d.ship();
}
"#,
        )],
        checks: &[
            Has("Order.ship", "f?.ship()", "Order"),
            Not("Order.ship", "d.ship()", "Other"),
            Def("Order.ship", "ship"),
        ],
    },
    Case {
        lang: "dart-cascade",
        files: &[(
            "app.dart",
            r#"class Order {
  void ship() {}
  void pack() {}
}
class Other {
  void ship() {}
}
void main() {
  Order()
    ..pack()
    ..ship();
  final o = Other();
  o.ship();
}
"#,
        )],
        checks: &[
            Has("Order.ship", "..ship()", "exact: Order"),
            Has("Order.pack", "..pack()", "exact: Order"),
            Not("Order.ship", "o.ship()", ""),
        ],
    },
    Case {
        lang: "dart-named-constructor",
        files: &[(
            "app.dart",
            r#"class Order {
  final String id;
  Order(this.id);
  Order.fromJson(String s) : id = s;
  factory Order.make() => Order('m');
  void ship() {}
}
class Other {
  void ship() {}
}
void main() {
  final a = Order.fromJson('j');
  a.ship();
  var b = Order.make();
  b.ship();
  final c = Other();
  c.ship();
}
"#,
        )],
        checks: &[
            Has("Order.ship", "a.ship()", "exact: Order"),
            Has("Order.ship", "b.ship()", "exact: Order"),
            Not("Order.ship", "c.ship()", ""),
            Has("Order.fromJson", "Order.fromJson('j')", "exact: Order"),
        ],
    },
    Case {
        lang: "dart-static",
        files: &[(
            "app.dart",
            r#"class Store {
  static Store create() => Store();
  void save() {}
}
class Other {
  static Other create() => Other();
}
void main() {
  final s = Store.create();
  s.save();
  Other.create();
}
"#,
        )],
        checks: &[
            Has("Store.create", "Store.create()", "exact: Store (static)"),
            Not("Store.create", "Other.create()", ""),
            Has("Store.save", "s.save()", "exact: Store"),
        ],
    },
    Case {
        lang: "dart-getter",
        files: &[(
            "app.dart",
            r#"class Store {
  void save() {}
}
class Other {
  void save() {}
}
class Repo {
  Store get store => Store();
  Other other = Other();
}
void main() {
  final r = Repo();
  r.store.save();
  r.other.save();
}
"#,
        )],
        checks: &[
            Has(
                "Store.save",
                "r.store.save()",
                "exact: Store (field .store)",
            ),
            Not("Store.save", "r.other.save()", ""),
            Has("Other.save", "r.other.save()", "exact: Other"),
        ],
    },
    Case {
        lang: "dart-gap-extension-scope",
        files: &[
            (
                "a.dart",
                r#"class Order {
  void ship() { print('inst'); }
  void pay() { print('pay'); }
}
extension OrderX on Order {
  void ship() { print('extX'); }
  void track() {
    ship(); // own
    pay(); // inst
  }
}
extension ListX<T> on List<T> {
  void ship() { print('list'); }
}
"#,
            ),
            (
                "main.dart",
                r#"import 'a.dart';
void main() {
  final o = Order();
  o.ship();
  OrderX(o).ship();
  o.track();
  [1].ship();
}
"#,
            ),
        ],
        checks: &[
            Has("Order.ship", "o.ship();", "exact: Order"),
            Not("OrderX.ship", "o.ship();", ""),
            Has("OrderX.ship", "ship(); // own", "exact: OrderX"),
            Not("Order.ship", "ship(); // own", ""),
            Has("Order.pay", "pay(); // inst", "exact: Order"),
            Has("OrderX.ship", "OrderX(o).ship()", "exact: OrderX"),
            Has("ListX.ship", "[1].ship()", "exact: List"),
            Not("Order.ship", "[1].ship()", ""),
        ],
    },
    Case {
        lang: "dart-gap-extension-import",
        files: &[
            (
                "order.dart",
                r#"class Order {
  void ship() { print('inst'); }
}
class Sub extends Order {}
"#,
            ),
            (
                "e1.dart",
                r#"import 'order.dart';
extension E1 on Order {
  void label() { print('E1'); }
  void ship() { print('E1ship'); }
}
"#,
            ),
            (
                "e2.dart",
                r#"import 'order.dart';
extension E2 on Order {
  void label() { print('E2'); }
}
"#,
            ),
            (
                "main.dart",
                r#"import 'order.dart';
import 'e1.dart';
void main() {
  Order().label();
  Sub().ship();
}
"#,
            ),
        ],
        checks: &[
            Has("E1.label", "Order().label()", "exact"),
            Not("E2.label", "Order().label()", ""),
            Not("E1.ship", "Sub().ship()", ""),
            Has("Order.ship", "Sub().ship()", "exact: Sub"),
        ],
    },
    Case {
        lang: "dart-gap-implements",
        files: &[(
            "main.dart",
            r#"class Order {
  void ship() { print('Order'); }
}
class P {
  void ship() { print('P'); }
}
class Q extends P implements Order {}
mixin MM {
  void ship() { print('MM'); }
}
class R with MM implements Order {}
void main() {
  Q().ship();
  R().ship();
}
"#,
        )],
        checks: &[
            Not("Order.ship", "Q().ship()", "exact"),
            Not("Order.ship", "R().ship()", "exact"),
            Has("P.ship", "Q().ship()", "exact: Q"),
            Has("MM.ship", "R().ship()", "exact: R"),
        ],
    },
    Case {
        lang: "dart-gap-lexical",
        files: &[
            (
                "a.dart",
                r#"class A {
  void log() { print('A.log'); }
}
"#,
            ),
            (
                "util.dart",
                r#"void log() { print('top log'); }
"#,
            ),
            (
                "b.dart",
                r#"import 'a.dart';
import 'util.dart';
void pay() { print('top pay'); }
class Order {
  void pay() { print('Order.pay'); }
}
class B extends A {
  void run() { log(); }
}
extension BX on A {
  void run2() { log(); }
}
extension OX on Order {
  void t() { pay(); }
}
"#,
            ),
            (
                "main.dart",
                r#"import 'b.dart';
void main() {
  B().run();
  B().run2();
  Order().t();
}
"#,
            ),
        ],
        checks: &[
            Not("A.log", "log();", ""),
            Has("log", "void run() { log(); }", "exact: direct"),
            Has("log", "void run2() { log(); }", "exact: direct"),
            Not("Order.pay", "pay();", ""),
            Has("pay", "void t() { pay(); }", "exact: direct"),
        ],
    },
    Case {
        lang: "dart-gap-mixin-super",
        files: &[(
            "main.dart",
            r#"class Base {
  void ship() { print('Base'); }
}
mixin M1 on Base {
  void ship() { print('M1'); super.ship(); }
}
mixin M2 {
  void ship() { print('M2'); }
}
class C extends Base with M1, M2 {}
class D extends Base with M2, M1 {}
void main() {
  C().ship();
  D().ship();
}
"#,
        )],
        checks: &[
            Has("Base.ship", "super.ship()", "hierarchy: Base"),
            Not("Base.ship", "super.ship()", "exact"),
            Has("M2.ship", "super.ship()", "probable: M2"),
            Not("M1.ship", "super.ship()", ""),
            Has("M1.ship", "D().ship()", "exact: D"),
            Not("M1.ship", "C().ship()", "exact"),
            Has("M2.ship", "C().ship()", "exact: C"),
            Not("M2.ship", "D().ship()", "exact"),
        ],
    },
    Case {
        lang: "dart-gap-part-of-name",
        files: &[
            (
                "a.dart",
                r#"class Order {
  void ship() { print('a'); }
}
"#,
            ),
            (
                "b.dart",
                r#"class Order {
  void ship() { print('b'); }
}
"#,
            ),
            (
                "old.dart",
                r#"library old;
import 'a.dart';
part 'oldpart.dart';
void runOld() => inOld(Order());
"#,
            ),
            (
                "oldpart.dart",
                r#"part of old;
void inOld(Order o) { o.ship(); }
"#,
            ),
            (
                "main.dart",
                r#"import 'old.dart';
import 'b.dart';
void main() {
  runOld();
  Order().ship();
}
"#,
            ),
        ],
        checks: &[
            Has("a.Order.ship", "o.ship()", "exact: a.Order"),
            Not("b.Order.ship", "o.ship()", ""),
        ],
    },
    Case {
        lang: "dart-gap-map-callback",
        files: &[(
            "main.dart",
            r#"class Order {
  void ship() { print('ship'); }
}
class Cart {
  void ship() { print('cart'); }
}
void main() {
  final Map<String, Order> byId = {'a': Order()};
  byId.forEach((k, v) => v.ship());
  final Map<Order, Cart> m2 = {Order(): Cart()};
  m2.forEach((o, c) => o.ship());
  m2.forEach((o, c) => c.ship());
}
"#,
        )],
        checks: &[
            Has("Order.ship", "(k, v) => v.ship()", "exact: Order"),
            Has("Order.ship", "(o, c) => o.ship()", "exact: Order"),
            Has("Cart.ship", "(o, c) => c.ship()", "exact: Cart"),
            Not("Cart.ship", "(o, c) => o.ship()", ""),
            Not("Order.ship", "(o, c) => c.ship()", ""),
        ],
    },
    Case {
        lang: "dart-gap-generic-receivers",
        files: &[(
            "main.dart",
            r#"class Order {
  void ship() { print('ship'); }
}
class Cart {
  void ship() { print('cart'); }
}
class Box<T> {
  final T value;
  Box(this.value);
  T get() => value;
}
void main() {
  Box<Order>(Order()).value.ship();
  final b = Box<Order>(Order());
  b.get().ship();
  final List<Order> os = [Order()];
  os.first.ship();
  Object y = Order();
  if (y is Order) {
    y.ship();
  }
}
"#,
        )],
        checks: &[
            Has(
                "Order.ship",
                "Box<Order>(Order()).value.ship()",
                "exact: Order",
            ),
            Has("Order.ship", "b.get().ship()", "exact: Order"),
            Has("Order.ship", "os.first.ship()", "exact: Order"),
            Has("Order.ship", "y.ship()", "exact: Order"),
        ],
    },
    // `dart run`: Base.ship, Base._pack, Base.wrap: a name an import's combinators (all of
    // them) leave out, or another library's private one, is no top-level function in scope.
    Case {
        lang: "dart-gap-import-combinators",
        files: &[
            (
                "util.dart",
                r#"void ship() => print('util.ship');
void _pack() => print('util._pack');
void touchUtil() => _pack();
"#,
            ),
            (
                "util2.dart",
                r#"void wrap() => print('util2.wrap');
void grab() => print('util2.grab');
"#,
            ),
            (
                "main.dart",
                r#"import 'util.dart' hide ship;
import 'util2.dart' show grab, wrap hide wrap;
class Base {
  void ship() => print('Base.ship');
  void _pack() => print('Base._pack');
  void wrap() => print('Base.wrap');
}
class Sub extends Base {
  void a() { ship(); }
  void b() { _pack(); }
  void c() { wrap(); }
}
void main() {
  Sub()..a()..b()..c();
  touchUtil();
  grab();
}
"#,
            ),
        ],
        checks: &[
            Has("Base.ship", "void a() { ship(); }", "exact: Sub"),
            Has("Base._pack", "void b() { _pack(); }", "exact: Sub"),
            Has("Base.wrap", "void c() { wrap(); }", "exact: Sub"),
        ],
    },
    // `dart run`: Other.ship, Other.ship, Sub.ship, Sub.ship.
    Case {
        lang: "dart-gap-promotion",
        files: &[(
            "main.dart",
            r#"class Base { void ship() => print('Base.ship'); }
class Sub extends Base { @override void ship() => print('Sub.ship'); }
class Other extends Base { @override void ship() => print('Other.ship'); }
void neg(Base y) { if (y is! Sub) { y.ship(); } }
void reassigned(Base y) { if (y is Sub) { y = Other(); y.ship(); } }
void notSubtype(Sub y) { if (y is Base) { y.ship(); } }
void promoted(Base y) { if (y is Sub) { y.ship(); } }
void main() {
  neg(Other());
  reassigned(Sub());
  notSubtype(Sub());
  promoted(Sub());
}
"#,
        )],
        checks: &[
            Not("Sub.ship", "is! Sub", "exact"),
            Has("Other.ship", "is! Sub", "hierarchy"),
            Not("Sub.ship", "y = Other()", "exact"),
            Has("Other.ship", "y = Other()", "hierarchy"),
            Has("Sub.ship", "y is Base", "exact: Sub"),
            Not("Base.ship", "y is Base", "exact"),
            Has("Sub.ship", "void promoted", "exact: Sub"),
        ],
    },
    // `dart run`: OX.ship, Order.static ship.
    Case {
        lang: "dart-gap-static-member",
        files: &[(
            "main.dart",
            r#"class Order { static void ship() => print('Order.static ship'); }
extension OX on Order { void ship() => print('OX.ship'); }
void main() {
  Order().ship();
  Order.ship();
}
"#,
        )],
        checks: &[
            Has("OX.ship", "Order().ship()", "exact: Order"),
            Not("OX.ship", "Order.ship()", ""),
            Not("Order.ship", "Order().ship()", ""),
            Has("Order.ship", "Order.ship()", "exact: Order"),
        ],
    },
    // `dart run`: ReadX.read, Reader.read: `other.dart` does not import the extension.
    Case {
        lang: "dart-gap-extension-untyped",
        files: &[
            (
                "ext.dart",
                r#"extension ReadX on int { void read() => print('ReadX.read'); }
"#,
            ),
            (
                "other.dart",
                r#"class Reader { void read() => print('Reader.read'); }
get reader => Reader();
void elsewhere() { reader.read(); }
"#,
            ),
            (
                "main.dart",
                r#"import 'ext.dart';
import 'other.dart';
void main() {
  final n = [1, 2].length;
  n.read();
  elsewhere();
}
"#,
            ),
        ],
        checks: &[
            Has(
                "ReadX.read",
                "n.read()",
                "probable: int (extension on it, receiver type unknown)",
            ),
            Not("ReadX.read", "reader.read()", ""),
        ],
    },
    // `dart run`: local pack, local wrap, arg load, util.grab getter, top var.
    Case {
        lang: "dart-gap-local-shadow",
        files: &[
            (
                "util.dart",
                r#"void Function() get grab => () => print('util.grab getter');
"#,
            ),
            (
                "main.dart",
                r#"import 'util.dart';
class Base {
  void pack() => print('Base.pack');
  void wrap() => print('Base.wrap');
  void load() => print('Base.load');
  void grab() => print('Base.grab');
  void top() => print('Base.top');
}
final top = () => print('top var');
class Sub extends Base {
  void a() { void pack() => print('local pack'); pack(); }
  void b() { final wrap = () => print('local wrap'); wrap(); }
  void c(void Function() load) { load(); }
  void d() { grab(); }
  void e() { top(); }
}
void main() {
  final s = Sub();
  s.a();
  s.b();
  s.c(() => print('arg load'));
  s.d();
  s.e();
}
"#,
            ),
        ],
        checks: &[
            Not("Base.pack", "void a()", ""),
            Not("Base.wrap", "void b()", ""),
            Not("Base.load", "void c(", ""),
            Not("Base.grab", "void d()", ""),
            Not("Base.top", "void e()", ""),
        ],
    },
    // `dart run`: OtherX.ship (the hidden OrderX is no rival).
    Case {
        lang: "dart-gap-extension-hidden-rival",
        files: &[
            ("model.dart", "class Order {}\n"),
            (
                "ext.dart",
                r#"import 'model.dart';
extension OrderX on Order { void ship() => print('OrderX.ship'); }
"#,
            ),
            (
                "main.dart",
                r#"import 'model.dart';
import 'ext.dart' hide OrderX;
extension OtherX on Order { void ship() => print('OtherX.ship'); }
void hid(Order o) { o.ship(); }
void main() => hid(Order());
"#,
            ),
        ],
        checks: &[
            Has("OtherX.ship", "o.ship()", "exact: Order"),
            Not("OrderX.ship", "o.ship()", ""),
        ],
    },
    // `dart run`: ReadContext.read, ReadOther.read.
    Case {
        lang: "dart-gap-closure-param-shadow",
        files: &[(
            "main.dart",
            r#"class Ctx {}
class Other {}
extension ReadContext on Ctx { void read() => print('ReadContext.read'); }
extension ReadOther on Other { void read() => print('ReadOther.read'); }
typedef Create = void Function(Other context);
class P { P({required Create create}) { create(Other()); } }
Ctx get context => Ctx();
void main() { context.read();
  P(create: (context) { context.read(); });
}
"#,
        )],
        checks: &[
            Has(
                "ReadContext.read",
                "void main() { context.read();",
                "exact: Ctx",
            ),
            Not("ReadContext.read", "create: (context)", ""),
        ],
    },
    // `dart run`: OrderX.ship, BaseX.ship, BaseX.ship.
    Case {
        lang: "dart-gap-extension-specific",
        files: &[
            (
                "model.dart",
                r#"class Base {}
class Order extends Base {}
class Fancy extends Base {}
"#,
            ),
            (
                "ext.dart",
                r#"import 'model.dart';
extension BaseX on Base { void ship() => print('BaseX.ship'); }
extension OrderX on Order { void ship() => print('OrderX.ship'); }
"#,
            ),
            (
                "main.dart",
                r#"import 'model.dart';
import 'ext.dart' as p;
void main() {
  final o = Order();
  o.ship();
  Base b = Fancy();
  b.ship();
  p.BaseX(o).ship();
}
"#,
            ),
        ],
        checks: &[
            Has("OrderX.ship", "o.ship()", "exact: Order"),
            Not("BaseX.ship", "o.ship()", ""),
            Has("BaseX.ship", "b.ship()", "exact: Base"),
            Has("BaseX.ship", "p.BaseX(o).ship()", "exact: BaseX"),
        ],
    },
    // `dart run`: Base.ship, M.ship.
    Case {
        lang: "dart-gap-prefixed-supertype",
        files: &[
            (
                "base.dart",
                r#"class Base { void ship() => print('Base.ship'); }
mixin M { void ship() => print('M.ship'); }
"#,
            ),
            (
                "main.dart",
                r#"import 'base.dart' as p;
class PSub extends p.Base {}
class Mix extends p.Base with p.M {}
void main() {
  PSub().ship();
  Mix().ship();
}
"#,
            ),
        ],
        checks: &[
            Has("Base.ship", "PSub().ship()", "exact: PSub"),
            Has("M.ship", "Mix().ship()", "exact: Mix"),
            Not("Base.ship", "Mix().ship()", "exact"),
        ],
    },
    Case {
        lang: "kotlin-callable-reference",
        files: &[(
            "app.kt",
            r#"class Order {
    fun ship() {}
}

class Other {
    fun ship() {}
}

fun run(list: List<Order>, others: List<Other>) {
    list.forEach(Order::ship)
    others.forEach(Other::ship)
}
"#,
        )],
        checks: &[
            Has("Order.ship", "Order::ship", "Order"),
            Not("Order.ship", "Other::ship", "Other"),
            Def("Order.ship", "ship"),
        ],
    },
    Case {
        lang: "scala-enum-def",
        files: &[(
            "app.scala",
            r#"enum Color {
  case Red
  def paint(): Unit = ()
}

class Other {
  def paint(): Unit = ()
}

object App {
  def run(): Unit = {
    Color.Red.paint()
    val d = new Other()
    d.paint()
  }
}
"#,
        )],
        checks: &[
            Has("Color.paint", "Color.Red.paint()", "Color"),
            Not("Color.paint", "d.paint()", "Other"),
            Def("Color.paint", "paint"),
        ],
    },
    Case {
        lang: "scala-extension-method",
        files: &[(
            "app.scala",
            r#"class Order
class Other {
  def ship2(): Unit = ()
}

extension (o: Order) def ship2(): Unit = ()

object App {
  def run(): Unit = {
    val o = new Order()
    o.ship2()
    val d = new Other()
    d.ship2()
  }
}
"#,
        )],
        checks: &[
            Has("ship2", "o.ship2()", "Order"),
            Def("ship2", "ship2"),
            Has("Order.ship2", "o.ship2()", "Order"),
            Not("Order.ship2", "d.ship2()", "Other"),
            Def("Order.ship2", "ship2"),
        ],
    },
    Case {
        lang: "zig-struct-init",
        files: &[(
            "app.zig",
            r#"pub const Order = struct {
    x: i32,
    pub fn ship(self: Order) void {
        _ = self;
    }
};

pub const Other = struct {
    x: i32,
    pub fn ship(self: Other) void {
        _ = self;
    }
};

pub fn run() void {
    const o = Order{ .x = 1 };
    o.ship();
    const d = Other{ .x = 2 };
    d.ship();
}
"#,
        )],
        checks: &[
            Has("Order.ship", "o.ship()", "Order"),
            Not("Order.ship", "d.ship()", "Other"),
            Def("Order.ship", "ship"),
        ],
    },
    Case {
        lang: "zig-optional-type",
        files: &[(
            "app.zig",
            r#"pub const Order = struct {
    x: i32,
    pub fn ship(self: *Order) void {
        _ = self;
    }
};

pub const Other = struct {
    x: i32,
    pub fn ship(self: *Other) void {
        _ = self;
    }
};

pub fn run(p: ?*Order) void {
    p.?.ship();
    var d = Other{ .x = 2 };
    d.ship();
}
"#,
        )],
        checks: &[
            Has("Order.ship", "p.?.ship()", "Order"),
            Not("Order.ship", "d.ship()", "Other"),
            Def("Order.ship", "ship"),
        ],
    },
    Case {
        lang: "zig-enum-method",
        files: &[(
            "app.zig",
            r#"pub const Color = enum {
    red,
    pub fn paint(self: Color) void {
        _ = self;
    }
};

pub const Other = struct {
    pub fn paint(self: Other) void {
        _ = self;
    }
};

pub fn run() void {
    const c: Color = .red;
    c.paint();
    const d: Other = .{};
    d.paint();
}
"#,
        )],
        checks: &[
            Has("Color.paint", "c.paint()", "Color"),
            Not("Color.paint", "d.paint()", "Other"),
            Def("Color.paint", "paint"),
        ],
    },
    Case {
        lang: "vb-cast-inference",
        files: &[(
            "app.vb",
            r#"Public Class Order
    Public Sub Ship()
    End Sub
End Class

Public Class Other
    Public Sub Ship()
    End Sub
End Class

Module App
    Sub Run(o As Object, d As Other)
        Dim t = DirectCast(o, Order)
        t.Ship()
        d.Ship()
    End Sub
End Module
"#,
        )],
        checks: &[
            Has("Order.Ship", "t.Ship()", "Order"),
            Not("Order.Ship", "d.Ship()", "Other"),
            Def("Order.Ship", "Ship"),
        ],
    },
    Case {
        lang: "vb-foreach-element",
        files: &[(
            "app.vb",
            r#"Imports System.Collections.Generic

Public Class Order
    Public Sub Ship()
    End Sub
End Class

Public Class Other
    Public Sub Ship()
    End Sub
End Class

Module App
    Sub Run()
        Dim items As New List(Of Order)
        For Each x In items
            x.Ship()
        Next
        Dim d As New Other()
        d.Ship()
    End Sub
End Module
"#,
        )],
        checks: &[
            Has("Order.Ship", "x.Ship()", "Order"),
            Not("Order.Ship", "d.Ship()", "Other"),
            Def("Order.Ship", "Ship"),
        ],
    },
    Case {
        lang: "vb-lambda-param",
        files: &[(
            "app.vb",
            r#"Public Class Order
    Public Sub Ship()
    End Sub
End Class

Public Class Other
    Public Sub Ship()
    End Sub
End Class

Module App
    Sub Run()
        Dim f = Sub(z As Order) z.Ship()
        Dim d As New Other()
        d.Ship()
    End Sub
End Module
"#,
        )],
        checks: &[
            Has("Order.Ship", "z.Ship()", "Order"),
            Not("Order.Ship", "d.Ship()", "Other"),
            Def("Order.Ship", "Ship"),
        ],
    },
    Case {
        lang: "swift-init-def",
        files: &[(
            "app.swift",
            r#"class Order {
    init(n: Int) {}
}

class Other {
    init(n: Int) {}
}

func run() {
    let o = Order(n: 1)
    let d = Other(n: 2)
}
"#,
        )],
        checks: &[
            Has("Order.init", "Order(n: 1)", "Order"),
            Not("Order.init", "Other(n: 2)", "Other"),
            Def("Order.init", "init"),
        ],
    },
    Case {
        lang: "c-typedef",
        files: &[(
            "app.c",
            r#"typedef struct {
    int x;
} Point;

typedef struct {
    int x;
} Other;

void move(Point *p) {
    p->x = 1;
}

void reset(Other *o) {
    o->x = 0;
}
"#,
        )],
        checks: &[Not("Point", "Other *o", "Point"), Def("Point", "Point")],
    },
    Case {
        lang: "rust-assoc-type-not-alias",
        files: &[(
            "main.rs",
            r#"struct Order;
impl Order { fn ship(&self) {} }
struct Item;
impl Item { fn ship(&self) {} }
struct A;
impl Iterator for A {
    type Item = Order;
    fn next(&mut self) -> Option<Order> { None }
}
fn use_item(i: Item) {
    i.ship();
}
"#,
        )],
        checks: &[Has("Item.ship", "i.ship()", "Item")],
    },
    Case {
        lang: "swift-nested-typealias",
        files: &[(
            "app.swift",
            r#"struct Order { func ship() {} }
struct Element { func ship() {} }
struct Bag {
    typealias Element = Order
}
func run(e: Element) {
    e.ship()
}
"#,
        )],
        checks: &[Has("Element.ship", "e.ship()", "Element")],
    },
    Case {
        lang: "vb-cast-then-call",
        files: &[(
            "app.vb",
            r#"Public Class Line
    Public Sub Ship()
    End Sub
End Class
Public Class Order
    Public Sub Ship()
    End Sub
    Public Function GetLine() As Line
        Return New Line()
    End Function
End Class
Module App
    Sub Run(o As Object)
        Dim b = DirectCast(o, Order).GetLine()
        b.Ship()
    End Sub
End Module
"#,
        )],
        checks: &[Has("Line.Ship", "b.Ship()", "Line")],
    },
    Case {
        lang: "java-method-annotation",
        files: &[(
            "App.java",
            r#"@interface Marker { String value(); }
@interface Other { String value(); }
class A {
    @Marker(value = "m") void f() {}
    @Marker("short") void g() {}
    @Other(value = "o") void h() {}
}
"#,
        )],
        checks: &[
            Has("Marker.value", "@Marker(value = \"m\") void f()", "Marker"),
            Has("Marker.value", "@Marker(\"short\") void g()", "Marker"),
            Not("Marker.value", "@Other(value", "Other"),
            Def("Marker.value", "value"),
        ],
    },
    Case {
        lang: "cpp-template-receiver",
        files: &[(
            "main.cpp",
            r#"template <typename T>
struct Bx {
    void put(T v) {}
};

struct Other {
    void put(int v) {}
};

void run(Bx<int>& c, Other& d) {
    c.put(1);
    d.put(2);
}
"#,
        )],
        checks: &[
            Has("Bx.put", "c.put(1)", "Bx"),
            Not("Bx.put", "d.put(2)", "Other"),
            Def("Bx.put", "put"),
        ],
    },
    Case {
        lang: "cpp-using-alias",
        files: &[(
            "main.cpp",
            r#"struct Order {
    void ship() {}
};

struct Other {
    void ship() {}
};

using Alias = Order;

void run() {
    Alias a;
    a.ship();
    Other d;
    d.ship();
}
"#,
        )],
        checks: &[
            Has("Order.ship", "a.ship()", "Order"),
            Not("Order.ship", "d.ship()", "Other"),
            Def("Order.ship", "ship"),
        ],
    },
    Case {
        lang: "cpp-reference-params",
        files: &[(
            "a.cpp",
            r#"struct Order { void ship() {} };
struct Other { void ship() {} };
void r1(Order& c, Other& d) { c.ship(); d.ship(); }
void r2(const Order& c) { c.ship(); }
"#,
        )],
        checks: &[
            Has("Order.ship", "c.ship(); d.ship();", "Order"),
            Has("Order.ship", "const Order& c) { c.ship(); }", "Order"),
            Def("Order.ship", "ship"),
        ],
    },
    Case {
        lang: "cpp-member-alias-not-alias",
        files: &[(
            "a.cpp",
            r#"struct Order { void ship() {} };
struct Item { void ship() {} };
struct Holder {
    using Item = Order;
};
void run(Item& i) { i.ship(); }
"#,
        )],
        checks: &[Has("Item.ship", "i.ship()", "Item")],
    },
    Case {
        lang: "rust-fn-scoped-alias",
        files: &[(
            "main.rs",
            r#"struct Order;
impl Order { fn save(&self) {} }
struct Item;
impl Item { fn save(&self) {} }
fn a() { type T = Order; let x: T = Order; x.save(); }
fn b() { type T = Item; let y: T = Item; y.save(); }
"#,
        )],
        checks: &[
            Not("Order.save", "y.save()", "Order"),
            Def("Order.save", "save"),
        ],
    },
    Case {
        lang: "cpp-template-member-alias",
        files: &[(
            "a.cpp",
            r#"struct Item { void save() {} };
struct Order { void save() {} };
struct Box { template <class T> using Ptr = Order; };
void run(Item i) { i.save(); }
"#,
        )],
        checks: &[Has("Item.save", "i.save()", "Item")],
    },
    Case {
        lang: "rust-closure-param",
        files: &[(
            "app.rs",
            r#"pub struct Order;
impl Order {
    pub fn ship(&self) {}
}

pub struct Other;
impl Other {
    pub fn ship(&self) {}
}

pub fn each<F: Fn(&Order)>(xs: &[Order], f: F) {
    for x in xs {
        f(x);
    }
}

pub fn run(orders: Vec<Order>, d: Other) {
    each(&orders, |o| o.ship());
    d.ship();
}
"#,
        )],
        checks: &[
            Has("Order.ship", "o.ship()", "Order"),
            Not("Order.ship", "d.ship()", "Other"),
            Def("Order.ship", "ship"),
        ],
    },
    Case {
        lang: "rust-for-loop-element",
        files: &[(
            "app.rs",
            r#"pub struct Order;
impl Order {
    pub fn ship(&self) {}
}

pub struct Other;
impl Other {
    pub fn ship(&self) {}
}

pub fn run(orders: Vec<Order>, d: Other) {
    for o in &orders {
        o.ship();
    }
    for o in orders.iter() {
        o.ship(); // iter form
    }
    d.ship();
}
"#,
        )],
        checks: &[
            Has("Order.ship", "o.ship(); // iter form", "Order"),
            Not("Order.ship", "d.ship()", "Other"),
            Def("Order.ship", "ship"),
            Has("Order.ship", "o.ship();", "Order"),
        ],
    },
    Case {
        lang: "rust-iter-map",
        files: &[(
            "app.rs",
            r#"pub struct Order;
impl Order {
    pub fn ship(&self) {}
}

pub struct Other;
impl Other {
    pub fn ship(&self) {}
}

pub fn run(orders: Vec<Order>, d: Other) {
    orders.iter().for_each(|o| o.ship());
    d.ship();
}
"#,
        )],
        checks: &[
            Has("Order.ship", "o.ship()", "Order"),
            Not("Order.ship", "d.ship()", "Other"),
            Def("Order.ship", "ship"),
        ],
    },
    Case {
        lang: "python-module-level-locals",
        files: &[(
            "app.py",
            r#"class Order:
    def ship(self):
        pass


class Other:
    def ship(self):
        pass


o = Order()
o.ship()
d = Other()
d.ship()
"#,
        )],
        checks: &[
            Has("Order.ship", "o.ship()", "Order"),
            Not("Order.ship", "d.ship()", "Other"),
            Def("Order.ship", "ship"),
        ],
    },
    Case {
        lang: "python-comprehension-element",
        files: &[(
            "app.py",
            r#"class Order:
    def ship(self):
        pass


class Other:
    def ship(self):
        pass


def run(orders: list[Order], d: Other):
    [o.ship() for o in orders]
    d.ship()
"#,
        )],
        checks: &[
            Has("Order.ship", "o.ship()", "Order"),
            Not("Order.ship", "d.ship()", "Other"),
            Def("Order.ship", "ship"),
        ],
    },
    Case {
        lang: "python-with-as",
        files: &[(
            "app.py",
            r#"class Order:
    def __enter__(self):
        return self

    def __exit__(self, *exc):
        return False

    def ship(self):
        pass


class Other:
    def ship(self):
        pass


def run(d: Other):
    with Order() as o:
        o.ship()
    d.ship()
"#,
        )],
        checks: &[
            Has("Order.ship", "o.ship()", "Order"),
            Not("Order.ship", "d.ship()", "Other"),
            Def("Order.ship", "ship"),
        ],
    },
    Case {
        lang: "python-module-global-in-function",
        files: &[(
            "app.py",
            r#"class Order:
    def ship(self):
        pass


class Other:
    def ship(self):
        pass


GLOBAL_ORDER = Order()
OTHER = Other()


def run():
    GLOBAL_ORDER.ship()
    OTHER.ship()
"#,
        )],
        checks: &[
            Has("Order.ship", "GLOBAL_ORDER.ship()", "Order"),
            Not("Order.ship", "OTHER.ship()", "Other"),
            Def("Order.ship", "ship"),
        ],
    },
    Case {
        lang: "typescript-module-level-const",
        files: &[(
            "a.ts",
            r#"class Order { ship(): void {} }
class Other { ship(): void {} }

const o = new Order();
o.ship();
const d = new Other();
d.ship();

function run() {
  o.ship();
}
"#,
        )],
        checks: &[
            Has("Order.ship", "o.ship();", "Order"),
            Not("Order.ship", "d.ship()", "Other"),
            Def("Order.ship", "ship"),
        ],
    },
    Case {
        lang: "ruby-block-param",
        files: &[(
            "app.rb",
            r#"class Order
  def ship
  end
end

class Other
  def ship
  end
end

def run
  orders = [Order.new]
  orders.each { |o| o.ship }
  d = Other.new
  d.ship
end
"#,
        )],
        checks: &[
            Has("Order.ship", "o.ship", "Order"),
            Not("Order.ship", "d.ship", "Other"),
            Def("Order.ship", "ship"),
        ],
    },
    Case {
        lang: "ruby-rescue-binding",
        files: &[(
            "app.rb",
            r#"class Err < StandardError
  def boom
  end
end

class Err2 < StandardError
  def boom
  end
end

def run
  begin
    raise Err
  rescue Err => e
    e.boom
  rescue Err2 => d
    d.boom
  end
end
"#,
        )],
        checks: &[
            Has("Err.boom", "e.boom", "Err"),
            Not("Err.boom", "d.boom", "Err2"),
            Def("Err.boom", "boom"),
        ],
    },
    Case {
        lang: "pascal-program-level-var",
        files: &[(
            "app.pas",
            r#"program App;

type
  TOrder = class
  public
    procedure Ship;
  end;

  TOther = class
  public
    procedure Ship;
  end;

procedure TOrder.Ship;
begin
end;

procedure TOther.Ship;
begin
end;

var
  O: TOrder;
  D: TOther;

procedure Run;
begin
  O.Ship;
  D.Ship;
end;

begin
  O := TOrder.Create;
  D := TOther.Create;
  Run;
end.
"#,
        )],
        checks: &[
            Has("TOrder.Ship", "O.Ship;", "TOrder"),
            Not("TOrder.Ship", "D.Ship;", "TOther"),
            Def("TOrder.Ship", "Ship"),
        ],
    },
    Case {
        lang: "go-generic-call",
        files: &[(
            "main.go",
            r#"package main

type Order struct{ ok bool }

func (o Order) Ship() {}

type Other struct{}

func (o Other) Map(xs []Order) {}

func Map[T any](xs []T) {}

func run(orders []Order, d Other) {
	Map[Order](orders)
	d.Map(orders)
}

func main() {
	run(nil, Other{})
}
"#,
        )],
        checks: &[Has("Map", "Map[Order](orders)", ""), Def("Map", "Map")],
    },
    Case {
        lang: "cpp-trailing-return",
        files: &[(
            "main.cpp",
            r#"struct Order {
  void ship() {}
};

struct Other {
  void ship() {}
};

auto make() -> Order {
  return Order();
}

void run(Other d) {
  make().ship();
  d.ship();
}

int main() {
  run(Other());
  return 0;
}
"#,
        )],
        checks: &[
            Has("Order.ship", "make().ship();", "Order"),
            Not("Order.ship", "d.ship();", "Other"),
            Def("Order.ship", "ship"),
        ],
    },
    Case {
        lang: "csharp-collection-direct-call",
        files: &[(
            "App.cs",
            r#"using System.Collections.Generic;

public class Cart
{
    public void Clear() { }
}

public class App
{
    public void Run(Cart cart, List<Cart> carts)
    {
        cart.Clear();
        carts.Clear();
    }
}
"#,
        )],
        checks: &[
            Has("Cart.Clear", "cart.Clear();", "Cart"),
            Not("Cart.Clear", "carts.Clear();", "Cart"),
            Def("Cart.Clear", "Clear"),
        ],
    },
    Case {
        lang: "csharp-wrapper-named-user-type",
        files: &[(
            "App.cs",
            r#"public class Order { }

public class Result<T>
{
    public T Value;
    public void AddError(string message) { }
}

public class Other
{
    public void AddError(string message) { }
}

public class App
{
    public void Run(Other other)
    {
        Result<Order> r = new Result<Order>();
        r.AddError("x");
        other.AddError("y");
    }
}
"#,
        )],
        checks: &[
            Has("Result.AddError", "r.AddError(\"x\");", "Result"),
            Not("Result.AddError", "other.AddError", "Result"),
            Def("Result.AddError", "AddError"),
        ],
    },
    Case {
        lang: "scala-extension-receiver",
        files: &[(
            "app.scala",
            r#"class Order {
  def ship(): Unit = ()
}

class Other {
  def ship(): Unit = ()
}

extension (o: Order) def shipTwice(): Unit = o.ship()

object App {
  def run(d: Other): Unit = d.ship()
}
"#,
        )],
        checks: &[
            Has("Order.ship", "o.ship()", "Order"),
            Not("Order.ship", "d.ship()", "Other"),
            Def("Order.ship", "ship"),
        ],
    },
    Case {
        lang: "python-param-shadows-module",
        files: &[(
            "app.py",
            r#"class Order:
    def save(self):
        pass


class Other:
    def save(self):
        pass


o = Order()


def f(o):
    o.save()  # in-f


def g(src):
    a, o = src()
    o.save()  # in-g


def h():
    o.save()  # in-h
"#,
        )],
        checks: &[
            Has("Order.save", "o.save()  # in-h", "Order"),
            Not("Order.save", "o.save()  # in-f", "Order"),
            Not("Order.save", "o.save()  # in-g", "Order"),
        ],
    },
    Case {
        lang: "javascript-commonjs-static",
        files: &[
            (
                "order.js",
                r#"class Order {
  static create() {}
}
module.exports = Order;
"#,
            ),
            (
                "use.js",
                r#"const Order = require('./order');

function f() {
  Order.create();
}
"#,
            ),
        ],
        checks: &[
            Has("Order.create", "Order.create();", ""),
            Def("Order.create", "create"),
        ],
    },
    Case {
        lang: "pascal-field-beats-global",
        files: &[(
            "app.pas",
            r#"unit App;

interface

type
  TOrder = class
    procedure Save;
  end;

  TOther = class
    procedure Save;
  end;

  TRepo = class
    Item: TOther;
    procedure Run;
  end;

var
  Item: TOrder;

implementation

procedure TOrder.Save;
begin
end;

procedure TOther.Save;
begin
end;

procedure TRepo.Run;
begin
  Item.Save;
end;

end.
"#,
        )],
        checks: &[
            Has("TOther.Save", "Item.Save;", "TOther"),
            Not("TOther.Save", "Item.Save;", "TOrder"),
        ],
    },
    Case {
        lang: "python-class-attr-not-module",
        files: &[(
            "app.py",
            r#"class Order:
    def save(self):
        pass


class Holder:
    o = Order()

    def m(self):
        o.save()
"#,
        )],
        checks: &[
            Not("Order.save", "o.save()", "Order"),
            Def("Order.save", "save"),
        ],
    },
    Case {
        lang: "python-module-list-in-function",
        files: &[(
            "app.py",
            r#"class Cart:
    def clear(self):
        pass


carts: list[Cart] = []


def reset():
    carts.clear()
"#,
        )],
        checks: &[
            Not("Cart.clear", "carts.clear()", "Cart"),
            Def("Cart.clear", "clear"),
        ],
    },
    Case {
        lang: "csharp-user-list-class",
        files: &[(
            "App.cs",
            r#"public class Cart { }

public class List<T>
{
    public void Clear() { }
}

public class App
{
    public void Run(List<Cart> carts)
    {
        carts.Clear();
    }
}
"#,
        )],
        checks: &[
            Has("List.Clear", "carts.Clear();", "List"),
            Def("List.Clear", "Clear"),
        ],
    },
    Case {
        lang: "python-with-top-level",
        files: &[(
            "app.py",
            r#"class Order:
    def __enter__(self):
        return self

    def __exit__(self, *a):
        pass

    def save(self):
        pass


with Order() as o:
    o.save()
"#,
        )],
        checks: &[
            Has("Order.save", "o.save()", "Order"),
            Def("Order.save", "save"),
        ],
    },
    Case {
        lang: "typescript-destructure-shadows",
        files: &[(
            "a.ts",
            r#"class Order { save(): void {} }
declare function load(): { o: { save(): void } };

const o = new Order();

function f() {
  const { o } = load();
  o.save(); // in-f
}

function g() {
  o.save(); // in-g
}
"#,
        )],
        checks: &[
            Has("Order.save", "o.save(); // in-g", "Order"),
            Not("Order.save", "o.save(); // in-f", "Order"),
        ],
    },
    Case {
        lang: "typescript-lambda-param-shadows",
        files: &[(
            "a.ts",
            r#"class Order { save(): void {} }
class Other { save(): void {} }
const o = new Order();
function f(xs: Other[]) {
  xs.forEach(o => o.save());          // typed lambda param
  [1].map(o => o.save());             // unknown element (in-map)
  const g = (o: Other) => o.save();   // typed arrow param
}
function h() { o.save(); }            // real use (in-h)
"#,
        )],
        checks: &[
            Has("Order.save", "o.save(); }            // real use", "Order"),
            Not("Order.save", "[1].map(o => o.save());", "Order"),
            Not("Order.save", "xs.forEach(o => o.save())", "Order"),
            Not("Order.save", "const g = (o: Other)", "Order"),
        ],
    },
    Case {
        lang: "python-param-variants-shadow",
        files: &[(
            "app.py",
            r#"class Order:
    def save(self):
        pass


o = Order()


def a(o=None):
    o.save()  # in-a


def b(*o):
    o.save()  # in-b


def c(**o):
    o.save()  # in-c


def d(*o: int):
    o.save()  # in-d


def e(d):
    [o.save() for k, o in d.items()]  # in-e
    (o := d)
    o.save()  # in-f


def real():
    o.save()  # in-real
"#,
        )],
        checks: &[
            Has("Order.save", "o.save()  # in-real", "Order"),
            Not("Order.save", "# in-a", "Order"),
            Not("Order.save", "# in-b", "Order"),
            Not("Order.save", "# in-c", "Order"),
            Not("Order.save", "# in-d", "Order"),
            Not("Order.save", "# in-e", "Order"),
            Not("Order.save", "# in-f", "Order"),
        ],
    },
    Case {
        lang: "typescript-binders-shadow",
        files: &[(
            "a.ts",
            r#"class Order { save(): void {} }
const o = new Order();
declare const m: Map<string, Order>;

function a({ o }: any) {
  o.save(); // in-a
}
function b([x, o]: any) {
  o.save(); // in-b
}
function c() {
  try {
    throw 1;
  } catch (o) {
    o.save(); // in-c
  }
}
function d() {
  for (const [k, o] of m) {
    o.save(); // in-d
  }
}
function real() {
  o.save(); // in-real
}
"#,
        )],
        checks: &[
            Has("Order.save", "o.save(); // in-real", "Order"),
            Not("Order.save", "// in-a", "Order"),
            Not("Order.save", "// in-b", "Order"),
            Not("Order.save", "// in-c", "Order"),
            // `Map<string, Order>` destructuring binds `o: Order` per TypeScript semantics.
            Has("Order.save", "// in-d", "Order"),
        ],
    },
    Case {
        lang: "go-type-assertion",
        files: &[(
            "a.go",
            r#"package main

type Command struct{}

func (c *Command) UseLine() string { return "" }

type Other struct{}

func (o *Other) UseLine() string { return "" }

func usage(in interface{}, x interface{}) {
	c := in.(*Command)
	_ = c.UseLine()
	o := x.(*Other)
	_ = o.UseLine()
}
"#,
        )],
        checks: &[
            Has("Command.UseLine", "c.UseLine()", "Command"),
            Not("Command.UseLine", "o.UseLine()", "Command"),
            Def("Command.UseLine", "UseLine"),
        ],
    },
    Case {
        lang: "typescript-bare-name-builtin",
        files: &[(
            "a.ts",
            r#"class Router {
  match(path: string): boolean { return true; }
}

function run(router: Router, text: string, u: URL, m: Map<string, number>) {
  router.match('/x');
  text.match(/a/);
  const s = JSON.stringify(u);
  return u.toString() + m.get('a');
}
"#,
        )],
        checks: &[
            Has("match", "router.match('/x')", "Router"),
            Not("match", "text.match(/a/)", ""),
            Def("match", "match"),
        ],
    },
    Case {
        lang: "typescript-handler-alias",
        files: &[(
            "a.ts",
            r#"class Context { json(): void {} }
class Other { json(): void {} }
type Handler = (c: Context) => void;
function on(path: string, h: Handler) {}
on('/', (c) => c.json());
"#,
        )],
        checks: &[
            Has("Context.json", "(c) => c.json()", "Context"),
            Def("Context.json", "json"),
        ],
    },
    Case {
        lang: "typescript-handler-method",
        files: &[(
            "a.ts",
            r#"class Context { json(): void {} }
class Other { json(): void {} }
type Handler = (c: Context) => void;
class App {
  get(path: string, h: Handler): this { return this; }
}
const app = new App();
app.get('/', (c) => c.json());
"#,
        )],
        checks: &[
            Has("Context.json", "(c) => c.json()", "Context"),
            Def("Context.json", "json"),
        ],
    },
    Case {
        lang: "go-pkg-name-differs",
        files: &[
            (
                "command.go",
                r#"package cobra

type Command struct{}

func (c *Command) InitDefaultHelpFlag() {}

type Other struct{}

func (o *Other) InitDefaultHelpFlag() {}
"#,
            ),
            (
                "doc/man.go",
                r#"package doc

import "example.com/cobra"

func genMan(cmd *cobra.Command, o *cobra.Other) {
	cmd.InitDefaultHelpFlag()
	o.InitDefaultHelpFlag()
}
"#,
            ),
        ],
        checks: &[
            Has(
                "Command.InitDefaultHelpFlag",
                "cmd.InitDefaultHelpFlag()",
                "Command",
            ),
            Not(
                "Command.InitDefaultHelpFlag",
                "o.InitDefaultHelpFlag()",
                "Command",
            ),
            Def("Command.InitDefaultHelpFlag", "InitDefaultHelpFlag"),
        ],
    },
    Case {
        lang: "rust-if-let-some-binding",
        files: &[(
            "src/lib.rs",
            r#"pub struct Hunk;
impl Hunk {
    pub fn close(&mut self, n: i32) {}
}
pub struct Other;
impl Other {
    pub fn close(&mut self, n: i32) {}
}
fn flush(h_opt: &mut Option<Hunk>, o_opt: Option<Other>) {
    if let Some(mut h) = h_opt.take() {
        h.close(1);
    }
    let mut hunk: Option<Hunk> = None;
    if let Some(ref mut h) = hunk {
        h.close(2);
    }
    while let Some(h) = hunk.as_mut() {
        h.close(3);
    }
    if let Some(o) = o_opt {
        o.close(4);
    }
}
"#,
        )],
        checks: &[
            Has("Hunk.close", "h.close(1)", "exact: Hunk"),
            Has("Hunk.close", "h.close(2)", "exact: Hunk"),
            Has("Hunk.close", "h.close(3)", "exact: Hunk"),
            Not("Hunk.close", "o.close(4)", "Hunk"),
            Has("Other.close", "o.close(4)", "exact: Other"),
        ],
    },
    Case {
        lang: "module-constant-uses-ts",
        files: &[
            (
                "calc.ts",
                r#"export const RATE = 2;
export function apply(x: number) { return x * RATE; }
export function shadow(RATE: number) { return RATE + 41; }
"#,
            ),
            (
                "other.ts",
                r#"const RATE = 5;
export function other() { return RATE * 42; }
"#,
            ),
            (
                "use.ts",
                r#"import { RATE } from './calc';
import { RATE as R2 } from './calc';
import * as calc from './calc';
export function use(other: any) {
  const a = RATE * 43;
  const b = R2 * 44;
  const c = calc.RATE * 45;
  const o = { RATE: 46 };
  const s = "RATE 47";
  return other.RATE * 48;
}
"#,
            ),
        ],
        checks: &[
            Has("RATE", "x * RATE", "exact: read (same file)"),
            Not("RATE", "RATE + 41", ""),
            Has("RATE", "RATE * 43", "exact: read (import ./calc)"),
            Has("RATE", "R2 * 44", "exact: read (import ./calc)"),
            Has("RATE", "calc.RATE * 45", "exact: read (module calc)"),
            Not("RATE", "RATE: 46", ""),
            Not("RATE", "RATE 47", ""),
            Not("RATE", "other.RATE * 48", ""),
            Has("RATE", "RATE * 42", "same file"),
            Not("calc.ts RATE", "RATE * 42", ""),
        ],
    },
    Case {
        lang: "module-constant-uses-python",
        files: &[
            (
                "conf.py",
                r#"MAX_RETRY = 3

def retries():
    return MAX_RETRY + 41

def shadow(MAX_RETRY):
    return MAX_RETRY + 42

def local():
    MAX_RETRY = 7
    return MAX_RETRY + 49
"#,
            ),
            (
                "other.py",
                r#"MAX_RETRY = 9

def d():
    return MAX_RETRY + 43
"#,
            ),
            (
                "use.py",
                r#"from conf import MAX_RETRY
import conf
from conf import MAX_RETRY as MR

def a():
    return MAX_RETRY + 44

def b():
    x = conf.MAX_RETRY + 45
    return MR + 46

def c():
    return dict(MAX_RETRY=47), "MAX_RETRY 48"
"#,
            ),
        ],
        checks: &[
            Has("MAX_RETRY", "MAX_RETRY + 41", "exact: read (same file)"),
            Not("MAX_RETRY", "MAX_RETRY + 42", ""),
            Not("MAX_RETRY", "MAX_RETRY + 49", ""),
            Has("MAX_RETRY", "MAX_RETRY + 44", "exact: read (import conf)"),
            Has(
                "MAX_RETRY",
                "conf.MAX_RETRY + 45",
                "exact: read (module conf)",
            ),
            Has("MAX_RETRY", "MR + 46", "exact: read (import conf)"),
            Not("MAX_RETRY", "MAX_RETRY=47", ""),
            Not("conf.py MAX_RETRY", "MAX_RETRY + 43", ""),
        ],
    },
    Case {
        lang: "module-constant-uses-go",
        files: &[
            (
                "go.mod",
                r#"module example.com/m
go 1.21
"#,
            ),
            (
                "limits/limits.go",
                r#"package limits

const MaxN = 10

func Clamp(n int) int { return n + MaxN + 41 }

func Shadow(MaxN int) int { return MaxN + 42 }

type T struct{ MaxN int }

func Key() T { return T{MaxN: 46} }
"#,
            ),
            (
                "limits/more.go",
                r#"package limits

func Twice() int { return MaxN * 44 }
"#,
            ),
            (
                "other/other.go",
                r#"package other

const MaxN = 3

func F() int { return MaxN + 43 }
"#,
            ),
            (
                "app/app.go",
                r#"package app

import (
	"example.com/m/limits"
	lim "example.com/m/limits"
)

func Run(t limits.T) int {
	a := limits.MaxN + 45
	b := lim.MaxN + 47
	return a + b + t.MaxN + 48
}
"#,
            ),
        ],
        checks: &[
            Has("MaxN", "n + MaxN + 41", "exact: read (same file)"),
            Not("MaxN", "MaxN + 42", ""),
            Has("MaxN", "MaxN * 44", "exact: read (same package)"),
            Has("MaxN", "limits.MaxN + 45", "exact: read (module limits)"),
            Has("MaxN", "lim.MaxN + 47", "exact: read (module lim)"),
            Not("MaxN", "MaxN: 46", ""),
            Not("MaxN", "t.MaxN + 48", ""),
            Not("limits/limits.go MaxN", "MaxN + 43", ""),
        ],
    },
    Case {
        lang: "module-constant-uses-rust",
        files: &[
            (
                "src/limits.rs",
                r#"pub const CAP: usize = 4;

pub fn cap() -> usize {
    CAP + 41
}
"#,
            ),
            (
                "src/main.rs",
                r#"mod limits;
use limits::CAP;
use limits::CAP as C2;

mod other {
    pub const CAP: usize = 9;
    pub fn o() -> usize { CAP + 43 }
}

fn a() -> usize {
    CAP + C2 + 44
}

fn b() -> usize {
    limits::CAP + crate::limits::CAP + 45
}

fn main() {
    let CAP = 3;
    println!("{}", CAP + a() + b() + 42);
}
"#,
            ),
        ],
        checks: &[
            Has("CAP", "CAP + 41", "exact: read (same file)"),
            Has(
                "src/limits.rs CAP",
                "CAP + C2 + 44",
                "exact: read (import limits::CAP)",
            ),
            Has(
                "src/limits.rs CAP",
                "limits::CAP + crate::limits::CAP + 45",
                "exact: read (module limits)",
            ),
            Not("CAP", "a() + b() + 42", ""),
            Not("src/limits.rs CAP", "CAP + 43", ""),
        ],
    },
    Case {
        lang: "module-constant-uses-rust-crate-and-super",
        files: &[
            (
                "src/lib.rs",
                "mod util;\nmod flags;\npub const MAX_LA: usize = 128;\n",
            ),
            (
                "src/util.rs",
                "use crate::MAX_LA;\n\nfn f() -> usize {\n    MAX_LA + 51\n}\n\nfn g() -> usize {\n    super::MAX_LA + 52\n}\n",
            ),
            (
                "src/flags/mod.rs",
                "mod fish;\npub static ENC: &str = \"e\";\n",
            ),
            (
                "src/flags/fish.rs",
                "fn f() -> &'static str {\n    super::ENC\n}\n",
            ),
        ],
        checks: &[
            Has(
                "MAX_LA",
                "MAX_LA + 51",
                "exact: read (import crate::MAX_LA)",
            ),
            Has("MAX_LA", "super::MAX_LA + 52", "exact: read (module super)"),
            Has("ENC", "super::ENC", "exact: read (module super)"),
        ],
    },
    // TS dependency lookup by class (`inject(X)`, `injector.get(X)`, `inject<X>(TOKEN)`) is an `X`;
    // an unknown class or a repo-defined `inject`/`get` keeps the declared return type.
    Case {
        lang: "typescript-inject-lookup",
        files: &[
            (
                "user.ts",
                r#"export class UserService { load(): void {} }
export class Other { load(): void {} }
"#,
            ),
            (
                "page.ts",
                r#"import { inject, Injector } from '@angular/core';
import { UserService, Other } from './user';
class Registry { get(c: unknown): Other { return new Other(); } }
export class Page {
  private users = inject(UserService);
  private unknown = inject(MissingService);
  run(injector: Injector, reg: Registry): void {
    this.users.load();
    this.unknown.load();
    injector.get(UserService).load();
    const s = inject<UserService>(TOKEN);
    s.load();
    reg.get(UserService).load();
  }
}
"#,
            ),
            (
                "own.ts",
                r#"import { UserService, Other } from './user';
function inject(c: unknown): Other { return new Other(); }
export function own(): void {
  const o = inject(UserService);
  o.load();
}
"#,
            ),
        ],
        checks: &[
            Has("UserService.load", "this.users.load()", "UserService"),
            Has(
                "UserService.load",
                "injector.get(UserService).load()",
                "UserService",
            ),
            Has("UserService.load", "s.load()", "UserService"),
            Not("UserService.load", "this.unknown.load()", ""),
            Not("UserService.load", "reg.get(UserService).load()", ""),
            Has("Other.load", "reg.get(UserService).load()", "Other"),
            Not("UserService.load", "o.load()", ""),
            Has("Other.load", "o.load()", "Other"),
        ],
    },
    // TS untyped fields take their initializer's type, also from `this.x = new X()` in the
    // constructor; a local of the same name shadows the field.
    Case {
        lang: "typescript-field-initializers",
        files: &[(
            "svc.ts",
            r#"class Repo { save(): void {} }
class Cache { save(): void {} }
function makeRepo(): Repo { return new Repo(); }
export class Svc {
  repo = new Repo();
  made = makeRepo();
  cache;
  constructor() { this.cache = new Cache(); }
  go(): void {
    this.repo.save();
    this.made.save();
    this.cache.save();
  }
  shadow(): void { const made = new Cache(); made.save(); }
}
"#,
        )],
        checks: &[
            Has("Repo.save", "this.repo.save()", "Repo"),
            Has("Repo.save", "this.made.save()", "Repo"),
            Not("Repo.save", "this.cache.save()", ""),
            Not("Repo.save", "Cache(); made.save()", ""),
            Has("Cache.save", "this.cache.save()", "Cache"),
        ],
    },
    // TS `await db.find<Box>(k)` parses as a call of an await expression; the call still resolves.
    Case {
        lang: "typescript-await-type-args",
        files: &[(
            "db.ts",
            r#"class Item { open(): void {} }
class Box { open(): void {} }
class Db { async find<T>(k: string): Promise<Item> { return new Item(); } }
async function run(db: Db): Promise<void> {
  const it = await db.find<Box>('a');
  it.open();
}
"#,
        )],
        checks: &[
            Has("Item.open", "it.open()", "Item"),
            Not("Box.open", "it.open()", ""),
        ],
    },
    // TS `App["scene"]` and inline object types give member types; `window` is the builtin `Window`.
    Case {
        lang: "typescript-indexed-inline-window",
        files: &[(
            "view.ts",
            r#"class Scene { draw(): void {} }
class Layer { draw(): void {} }
class Emitter { addEventListener(n: string): void {} }
class App { scene: Scene = new Scene(); }
class View {
  scene: App["scene"];
  opts: { layer: Layer; size: number };
  go(): void {
    this.scene.draw();
    this.opts.layer.draw();
    window.addEventListener('resize');
  }
}
"#,
        )],
        checks: &[
            Has("Scene.draw", "this.scene.draw()", "Scene"),
            Not("Scene.draw", "this.opts.layer.draw()", ""),
            Has("Layer.draw", "this.opts.layer.draw()", "Layer"),
            Not("Emitter.addEventListener", "window.addEventListener", ""),
        ],
    },
    // TS `super.m()` calls the supertype's method, not the overriding one.
    Case {
        lang: "typescript-super",
        files: &[(
            "comp.ts",
            r#"class Base { helper(): void {} }
class Comp extends Base {
  helper(): void { super.helper(); }
  run(): void { this.helper(); }
}
"#,
        )],
        checks: &[
            Has("Base.helper", "super.helper()", "Base"),
            Not("Comp.helper", "super.helper()", ""),
            Has("Comp.helper", "this.helper()", "Comp"),
        ],
    },
    // TS a field typed by an interface with call signatures types callback parameters,
    // also through generic aliases and rest tuples (`...hs: [Mw<E>, Handler<E>]`).
    Case {
        lang: "typescript-callable-field",
        files: &[(
            "app.ts",
            r#"class Context<E> { json(): void {} }
class Other { json(): void {} }
type Handler<E> = (c: Context<E>, next: () => void) => void;
type Mw<E> = (c: Context<E>, next: () => void) => Promise<void>;
interface HandlerInterface<E> {
  (path: string, h: Handler<E>): void;
  (path: string, ...hs: [Mw<E>, Handler<E> & Mw<E>]): void;
}
class AppBase<E> {
  post!: HandlerInterface<E>;
}
function main(mw: Mw<string>): void {
  const app = new AppBase<string>();
  app.post('/x', async (c) => c.json());
  app.post('/y', mw, async (d) => d.json());
}
"#,
        )],
        checks: &[
            Has("Context.json", "(c) => c.json()", "Context"),
            Has("Context.json", "(d) => d.json()", "Context"),
            Not("Other.json", "(c) => c.json()", ""),
            Not("Other.json", "(d) => d.json()", ""),
        ],
    },
    // TS `export { Core as AppBase }`: a class extending `AppBase` inherits `Core`'s methods.
    Case {
        lang: "typescript-export-alias",
        files: &[
            (
                "app-base.ts",
                r#"class Core { route(p: string): void {} }
export { Core as AppBase };
"#,
            ),
            (
                "app.ts",
                r#"import { AppBase } from './app-base';
class Router { route(p: string): void {} }
export class App extends AppBase {}
function main(): void {
  const app = new App();
  app.route('/x');
}
"#,
            ),
        ],
        checks: &[
            Has("Core.route", "app.route('/x')", "App"),
            Not("Router.route", "app.route('/x')", ""),
        ],
    },
    // TS destructured parameters and `const { a, b: c } = call()` take the member types.
    Case {
        lang: "typescript-destructured-locals",
        files: &[(
            "pt.ts",
            r#"class Pt { move(): void {} }
class Other { move(): void {} }
interface Bag { pt: Pt; other: Other }
function mk(): Bag { return { pt: new Pt(), other: new Other() }; }
function run({ pt }: Bag): void {
  pt.move();
  const { other, pt: p2 } = mk();
  p2.move();
  other.move();
}
function inline({ q }: { q: Pt }): void { q.move(); }
"#,
        )],
        checks: &[
            Has("Pt.move", "pt.move()", "Pt"),
            Has("Pt.move", "p2.move()", "Pt"),
            Has("Pt.move", "q.move()", "Pt"),
            Not("Pt.move", "other.move()", ""),
            Has("Other.move", "other.move()", "Other"),
        ],
    },
    Case {
        lang: "ts-branches-agree",
        files: &[(
            "m.ts",
            r#"export class NullLogger { log() {} }
export class ConsoleLogger { log() {} }
function make(env: string) {
  if (env === 'test') return new NullLogger();
  return new ConsoleLogger();
}
export function use1() { make('x').log(); }
export function use3(c: boolean) { const t = c ? new NullLogger() : new ConsoleLogger(); t.log(); }
export function use5(c: boolean) { let x = new NullLogger(); if (c) x = new ConsoleLogger(); x.log(); }
export function use7() { let y = new NullLogger(); y.log(); y = new ConsoleLogger(); y.log(); }
export function use9(c: boolean) { const s = c ? new NullLogger() : new NullLogger(); s.log(); }
"#,
        )],
        checks: &[
            Not("NullLogger.log", "make('x').log()", "exact"),
            Not("NullLogger.log", "t.log()", "exact"),
            Not("NullLogger.log", "x.log()", "exact"),
            Has("NullLogger.log", "s.log()", "exact"),
            Has(
                "ConsoleLogger.log",
                "y = new ConsoleLogger(); y.log()",
                "exact",
            ),
        ],
    },
    Case {
        lang: "python-branches-and-none",
        files: &[(
            "m.py",
            r#"class A:
    def m(self): pass

class B:
    def m(self): pass

def f1(c):
    x = A()
    if c:
        x = B()
    x.m()

def f2(c):
    w = A() if c else B()
    w.m()

def f3(c):
    v = None
    for i in range(3):
        v = A()
    v.m()
"#,
        )],
        checks: &[
            Not("A.m", "x.m()", "exact"),
            Not("A.m", "w.m()", "exact"),
            Has("A.m", "v.m()", "exact"),
        ],
    },
    Case {
        lang: "java-library-logger-beside-repo-logger",
        files: &[
            (
                "src/main/java/com/acme/log/Logger.java",
                r#"package com.acme.log;
public class Logger { public void info(String m) {} }
"#,
            ),
            (
                "src/main/java/com/acme/svc/Svc.java",
                r#"package com.acme.svc;
import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
public class Svc {
  private static final Logger log = LoggerFactory.getLogger(Svc.class);
  private final Logger log2;
  public Svc(Logger l) { this.log2 = l; }
  public void run() { log.info("x"); log2.info("y"); }
}
"#,
            ),
            (
                "src/main/java/com/acme/svc/Svc2.java",
                r#"package com.acme.svc;
import com.acme.log.Logger;
public class Svc2 {
  private final Logger log = new Logger();
  public void run() { log.info("ok"); }
}
"#,
            ),
        ],
        checks: &[
            Has("Logger.info", r#"log.info("ok")"#, "exact"),
            Not("Logger.info", r#"log.info("x")"#, ""),
            Not("Logger.info", r#"log2.info("y")"#, ""),
        ],
    },
    Case {
        lang: "ts-library-logger-beside-repo-logger",
        files: &[
            (
                "src/common/logger.ts",
                r#"export class Logger { log(m: string) {} }
"#,
            ),
            (
                "src/app.service.ts",
                r#"import { Logger } from '@nestjs/common';
export class AppService {
  private readonly logger = new Logger(AppService.name);
  run() { this.logger.log('lib'); }
}
"#,
            ),
            (
                "src/other.service.ts",
                r#"import { Logger } from './common/logger';
export class OtherService {
  private readonly logger = new Logger();
  run() { this.logger.log('repo'); }
}
"#,
            ),
        ],
        checks: &[
            Has("Logger.log", "this.logger.log('repo')", "exact"),
            Not("Logger.log", "this.logger.log('lib')", ""),
        ],
    },
    Case {
        lang: "callees-load-supertype-files",
        files: &[
            (
                "core/base.ts",
                r#"export class Base { helper() { return 1; } }
"#,
            ),
            (
                "core/index.ts",
                r#"export * from './base';
"#,
            ),
            (
                "mid.ts",
                r#"import { Base } from './core';
export class Mid extends Base { mid() { return 2; } }
"#,
            ),
            (
                "leaf.ts",
                r#"import { Mid } from './mid';
export class Leaf extends Mid {
  run() { this.helper(); this.mid(); }
}
"#,
            ),
        ],
        checks: &[Out("Leaf.run", "base.ts: Base.helper()")],
    },
    Case {
        lang: "ts-ordinary-code",
        files: &[
            (
                "user.api.ts",
                r#"export class UserApi { load() { return 1; } }
export default new UserApi();
"#,
            ),
            (
                "user.ts",
                r#"export class User { display() { return ''; } }
"#,
            ),
            (
                "use.ts",
                r#"import userApi from './user.api';
import axios from 'axios';
import { User } from './user';
class W { foo() { return 1; } }
class B { w = new W(); }
export async function go() {
  userApi.load();
  const res = await axios.get<User>('/u');
  res.display();
  new B().w.foo();
  const m = new Map<string, User>();
  m.get('k')?.display();
}
"#,
            ),
        ],
        checks: &[
            Has("UserApi.load", "userApi.load()", "exact"),
            Not("User.display", "res.display()", "exact"),
            Has("W.foo", "new B().w.foo()", "exact"),
            Has("User.display", "m.get('k')?.display()", "exact"),
        ],
    },
    Case {
        lang: "ts-path-narrows-same-named-classes",
        files: &[
            (
                "a/UserService.ts",
                r#"export class UserService { load() { return 1; } }
"#,
            ),
            (
                "b/UserService.ts",
                r#"export class UserService { load() { return 2; } }
"#,
            ),
            (
                "a/use.ts",
                r#"import { UserService } from './UserService';
export function ua(s: UserService) { s.load(); }
"#,
            ),
            (
                "b/use.ts",
                r#"import { UserService } from './UserService';
export function ub(s: UserService) { s.load(); }
"#,
            ),
        ],
        checks: &[
            Has("a/UserService.ts UserService.load", "s.load()", "exact"),
            Not("a/UserService.ts UserService.load", "s.load()", "b/use.ts"),
            Def("a/UserService.ts UserService.load", "a/UserService.ts"),
        ],
    },
    Case {
        lang: "csharp-configure-options-lambda",
        files: &[(
            "A.cs",
            r#"using Microsoft.Extensions.DependencyInjection;
namespace App
{
    public class MailOptions { public void Validate() {} }
    public static class Setup
    {
        public static void Add(IServiceCollection services)
        {
            services.Configure<MailOptions>(o => o.Validate());
        }
    }
}
"#,
        )],
        checks: &[Has("MailOptions.Validate", "o.Validate()", "exact")],
    },
    Case {
        lang: "csharp-one-line-namespace",
        files: &[
            (
                "B.cs",
                r#"namespace App { public interface IS {} public class S : IS { public void Run() {} } }
"#,
            ),
            (
                "R.cs",
                r#"using Microsoft.Extensions.DependencyInjection;
namespace App { public static class R { public static void Add(IServiceCollection services) { services.AddScoped<IS, S>().BuildServiceProvider().GetService<S>().Run(); } } }
"#,
            ),
        ],
        checks: &[Has("S.Run", "GetService<S>()", "exact")],
    },
    Case {
        lang: "java-outer-this-consumer-entity-manager",
        files: &[(
            "src/app/A.java",
            r#"package app;
import java.util.function.Consumer;
import javax.persistence.EntityManager;
public class A {
  private Repo repo = new Repo();
  class Inner {
    void go() { A.this.repo.save(); }
  }
  void run(EntityManager em, long id) {
    Consumer<Repo> c = e -> e.save();
    em.find(User.class, id).greet();
  }
}
class Repo { void save() {} }
class User { void greet() {} }
"#,
        )],
        checks: &[
            Has("Repo.save", "A.this.repo.save()", "exact"),
            Has("Repo.save", "e -> e.save()", "exact"),
            Has("User.greet", "em.find(User.class, id).greet()", ""),
        ],
    },
    Case {
        lang: "vb-select-function-lambda",
        files: &[(
            "M.vb",
            r#"Imports System.Linq
Public Class Item
    Public Function Touch() As Integer
        Return 1
    End Function
End Class
Public Class Svc
    Public Sub Run(items As List(Of Item))
        Dim r = items.Select(Function(x) x.Touch()).ToList()
    End Sub
End Class
"#,
        )],
        checks: &[Has("Item.Touch", "x.Touch()", "")],
    },
    Case {
        lang: "callees-keep-same-named-classes-apart",
        files: &[
            (
                "src/com/app/Svc.java",
                r#"package com.app;
import com.a.Repo;
public class Svc {
  private final Repo a = new Repo();
  private final com.b.Repo b = new com.b.Repo();
  void run() {
    a.save();
    b.save();
  }
}
"#,
            ),
            (
                "src/com/a/Repo.java",
                r#"package com.a;
public class Repo { public void save() {} }
"#,
            ),
            (
                "src/com/b/Repo.java",
                r#"package com.b;
public class Repo { public void save() {} }
"#,
            ),
        ],
        checks: &[
            Out("Svc.run", "src/com/a/Repo.java"),
            Out("Svc.run", "src/com/b/Repo.java"),
        ],
    },
    Case {
        lang: "rust-use-groups-crate-names-and-library-logger",
        files: &[
            (
                "Cargo.toml",
                r#"[workspace]
members = ["crates/*"]
"#,
            ),
            (
                "crates/searcher/Cargo.toml",
                r#"[package]
name = "grep-searcher"
"#,
            ),
            (
                "crates/searcher/src/lib.rs",
                r#"pub mod e;
pub mod d;
pub mod logger;
pub mod svc;
"#,
            ),
            (
                "crates/searcher/src/e.rs",
                r#"#[derive(Default)]
pub struct Errs;
impl Errs { pub fn maybe_push(&mut self) {} }
"#,
            ),
            (
                "crates/searcher/src/d.rs",
                r#"use crate::{
    {e::Errs},
};
pub fn a() { let mut errs = Errs::default(); errs.maybe_push(); }
"#,
            ),
            (
                "crates/searcher/src/logger.rs",
                r#"pub struct Logger;
impl Logger { pub fn info(&self) {} }
"#,
            ),
            (
                "crates/searcher/src/svc.rs",
                r#"use log::Logger;
pub struct Svc { log: Logger }
impl Svc { pub fn run(&self) { self.log.info(); } }
"#,
            ),
            (
                "crates/printer/Cargo.toml",
                r#"[package]
name = "grep-printer"
"#,
            ),
            (
                "crates/printer/src/lib.rs",
                r#"use grep_searcher::e::Errs;
pub fn p(mut x: Errs) { x.maybe_push(); }
"#,
            ),
        ],
        checks: &[
            Has("Errs.maybe_push", "errs.maybe_push()", "exact"),
            Has("Errs.maybe_push", "x.maybe_push()", "exact"),
            Not("Logger.info", "self.log.info()", ""),
        ],
    },
    Case {
        lang: "csharp-namespace-relative-using",
        files: &[
            (
                "src/Internal/Orderer.cs",
                r#"namespace MediatR.Internal;
public static class Orderer { public static void Prioritize() {} }
"#,
            ),
            (
                "src/Pipeline/Behavior.cs",
                r#"namespace MediatR.Pipeline;
using Internal;
using System;
public class Behavior { void Go() { Orderer.Prioritize(); } }
"#,
            ),
        ],
        checks: &[Has("Orderer.Prioritize", "Orderer.Prioritize()", "exact")],
    },
    Case {
        lang: "swift-array-extension",
        files: &[(
            "Sources/E.swift",
            r#"extension [String] {
    func joinedWithAmpersands() -> String { joined(separator: "&") }
}
struct S {
    func go() -> String {
        var output: [String] = []
        output.append("a")
        return output.joinedWithAmpersands()
    }
}
"#,
        )],
        checks: &[Has(
            "joinedWithAmpersands",
            "output.joinedWithAmpersands()",
            "",
        )],
    },
    // A binding named like a property hides it, whether or not its type is known.
    Case {
        lang: "swift-shadowed-property",
        files: &[(
            "a.swift",
            r#"struct SBox { func area() -> Int { 1 } }
struct SDisc { func area() -> Int { 2 } }
class SHost {
    var box: SBox = SBox()
    func own() -> Int { return box.area() } // s-own
    func local(d: SDisc) -> Int { let box = d; return box.area() } // s-let
    func ifLet(d: SDisc?) -> Int { if let box = d { return box.area() } // s-if
        return box.area() } // s-after
    func guardLet(d: SDisc?) -> Int { guard let box = d else { return 0 }
        return box.area() } // s-guard
    func forIn(ds: [SDisc]) { for box in ds { _ = box.area() } } // s-for
    func closure(ds: [SDisc]) { ds.forEach { box in _ = box.area() } } // s-closure
    func ifCase(r: Result<SDisc, Error>) {
        if case .success(let box) = r { _ = box.area() } // s-case
    }
}
"#,
        )],
        checks: &[
            Has("SBox.area", "s-own", "exact: SBox"),
            Has("SBox.area", "s-after", "exact: SBox"),
            Has("SDisc.area", "s-let", "exact: SDisc"),
            Has("SDisc.area", "s-if", "exact: SDisc"),
            Has("SDisc.area", "s-guard", "exact: SDisc"),
            Not("SBox.area", "s-let", ""),
            Not("SBox.area", "s-if", ""),
            Not("SBox.area", "s-guard", ""),
            Not("SBox.area", "s-for", "exact"),
            Not("SBox.area", "s-closure", "exact"),
            Not("SBox.area", "s-case", "exact"),
            Has("area", "s-for", "unresolved"),
            Has("area", "s-closure", "unresolved"),
            Has("area", "s-case", "unresolved"),
        ],
    },
    Case {
        lang: "swift-self-property-over-parameter",
        files: &[(
            "a.swift",
            r#"struct Store { func save() {} }
struct Other { func save() {} }
class Screen {
  var opt: Store?
  func a(opt: Other?) {
    guard let opt = self.opt else { return }
    opt.save() // s-self
  }
  func b(opt: Other?) {
    guard let opt = opt else { return }
    opt.save() // s-param
  }
}
"#,
        )],
        checks: &[
            Has("Store.save", "// s-self", "exact"),
            Not("Other.save", "// s-self", ""),
            Has("Other.save", "// s-param", "exact"),
        ],
    },
    // An enum's cases, properties, methods and nested types are its members.
    Case {
        lang: "swift-enum-members",
        files: &[(
            "a.swift",
            r#"enum ERoute {
    case home
    case profile(id: String)
    static let limit = 40
    var title: String { return "t" }
    func open() {}
    static func parse(_ s: String) -> ERoute { return .profile(id: s) } // e-implicit
    struct Options { func apply() {} }
}
func e1(r: ERoute) { r.open() } // e-open
func e2(o: ERoute.Options) { o.apply() } // e-apply
func e3() -> ERoute { return ERoute.profile(id: "2") } // e-case
func e4() -> Int { return ERoute.limit } // e-limit
"#,
        )],
        checks: &[
            Def("ERoute.home", "a.swift:2"),
            Def("ERoute.title", "a.swift:5"),
            Has("ERoute.open", "e-open", "exact: ERoute"),
            Def("ERoute.parse", "a.swift:7"),
            Has("Options.apply", "e-apply", "exact"),
            Has("ERoute.profile", "e-case", "exact"),
            Has("ERoute.limit", "e-limit", "exact"),
        ],
    },
    // Stored and computed properties are defs, and what `body` calls is called by `body`.
    Case {
        lang: "swift-property-defs",
        files: &[(
            "a.swift",
            r#"struct PView {
    let name: String
    private var expanded = false
    var body: String { return pbadge() } // p-body
    private var header: String { return name }
}
func pbadge() -> String { return "" }
"#,
        )],
        checks: &[
            Out("a.swift", "PView"),
            Out("a.swift", "let name: String"),
            Out("a.swift", "var expanded"),
            Out("a.swift", "var body: String"),
            Def("body", "a.swift:4"),
            Def("PView.header", "a.swift:5"),
            Out("pbadge", "in `PView.body`"),
        ],
    },
    Case {
        lang: "ts-same-named-classes",
        files: &[
            (
                "src/billing/invoice.ts",
                r##"export class Invoice {
  total(): number { return 1; }
}
"##,
            ),
            (
                "src/shipping/invoice.ts",
                r##"export class Invoice {
  total(): number { return 2; }
}
"##,
            ),
            (
                "src/shipping/factory.ts",
                r##"import { Invoice } from './invoice';
export function makeShip(): Invoice { return new Invoice(); }
"##,
            ),
            (
                "src/log/logger.ts",
                r##"export class Logger {
  log(m: string): void {}
}
"##,
            ),
            (
                "src/audit.ts",
                r##"import { Logger } from './log/logger';
export function audit(l: Logger) { l.log('own'); }
"##,
            ),
            (
                "src/app.ts",
                r##"import { Invoice } from './billing/invoice';
import { Invoice as ShipInvoice } from './shipping/invoice';
import * as ship from './shipping/invoice';
import { makeShip } from './shipping/factory';
import { Logger } from '@nestjs/common';
export class App {
  private bill: Invoice = new Invoice();
  private parcel: ShipInvoice;
  private logger = new Logger('app');
  constructor(parcel: ShipInvoice) { this.parcel = parcel; }
  run(list: ship.Invoice[]): void {
    this.bill.total(); // b1
    this.parcel.total(); // s1
    makeShip().total(); // s2
    new ShipInvoice().total(); // s3
    const n: ship.Invoice = makeShip();
    n.total(); // s4
    list.forEach(i => i.total()); // s5
    this.logger.log('x'); // lib
  }
}
"##,
            ),
        ],
        checks: &[
            Has("src/billing/invoice.ts Invoice.total", "b1", "exact"),
            Not("src/shipping/invoice.ts Invoice.total", "b1", ""),
            Has("src/shipping/invoice.ts Invoice.total", "s1", "exact"),
            Not("src/billing/invoice.ts Invoice.total", "s1", ""),
            Has("src/shipping/invoice.ts Invoice.total", "s2", "exact"),
            Not("src/billing/invoice.ts Invoice.total", "s2", ""),
            Has("src/shipping/invoice.ts Invoice.total", "s3", "exact"),
            Not("src/billing/invoice.ts Invoice.total", "s3", ""),
            Has("src/shipping/invoice.ts Invoice.total", "s4", "exact"),
            Not("src/billing/invoice.ts Invoice.total", "s4", ""),
            Has("src/shipping/invoice.ts Invoice.total", "s5", "exact"),
            Not("src/billing/invoice.ts Invoice.total", "s5", ""),
            Has("Logger.log", "own", "exact"),
            Not("Logger.log", "lib", "exact"),
            NoOut("App.run", "log/logger.ts"),
        ],
    },
    Case {
        lang: "java-same-named-classes",
        files: &[
            (
                "src/shop/billing/Invoice.java",
                r##"package shop.billing;
public class Invoice {
  public static final int MAX = 1;
  public int amount;
  public int total() { return 1; }
}
"##,
            ),
            (
                "src/shop/shipping/Invoice.java",
                r##"package shop.shipping;
public class Invoice {
  public static final int MAX = 2;
  public int amount;
  public int total() { return 2; }
}
"##,
            ),
            (
                "src/shop/shipping/Factory.java",
                r##"package shop.shipping;
public class Factory {
  public static Invoice make() { return new Invoice(); }
}
"##,
            ),
            (
                "src/shop/log/Logger.java",
                r##"package shop.log;
public class Logger {
  public void info(String m) {}
}
"##,
            ),
            (
                "src/shop/app/Audit.java",
                r##"package shop.app;
import shop.log.Logger;
public class Audit {
  void go(Logger l) { l.info("own"); }
}
"##,
            ),
            (
                "src/shop/app/Checkout.java",
                r##"package shop.app;
import shop.billing.Invoice;
import shop.shipping.Factory;
import java.util.List;
import java.util.Optional;
import java.util.logging.Logger;
public class Checkout {
  private final Invoice bill = new Invoice();
  private shop.shipping.Invoice parcel;
  private final Logger log = Logger.getLogger("x");
  int run(List<shop.shipping.Invoice> list) {
    int n = bill.total(); // b1
    n += parcel.total(); // s1
    n += Factory.make().total(); // s2
    n += list.stream().mapToInt(shop.shipping.Invoice::total).sum(); // s3
    n += list.stream().mapToInt(i -> i.total()).sum(); // s4
    n += Optional.of(bill).map(Invoice::total).orElse(0); // b2
    log.info("x"); // lib
    n += bill.amount; // fb
    n += parcel.amount; // fs
    n += Invoice.MAX; // cb
    n += shop.shipping.Invoice.MAX; // cs
    return n;
  }
}
"##,
            ),
        ],
        checks: &[
            Has("src/shop/billing/Invoice.java Invoice.total", "b1", "exact"),
            Not("src/shop/shipping/Invoice.java Invoice.total", "b1", ""),
            Has("src/shop/billing/Invoice.java Invoice.total", "b2", "exact"),
            Not("src/shop/shipping/Invoice.java Invoice.total", "b2", ""),
            Has(
                "src/shop/shipping/Invoice.java Invoice.total",
                "s1",
                "exact",
            ),
            Not("src/shop/billing/Invoice.java Invoice.total", "s1", ""),
            Has(
                "src/shop/shipping/Invoice.java Invoice.total",
                "s2",
                "exact",
            ),
            Not("src/shop/billing/Invoice.java Invoice.total", "s2", ""),
            Has(
                "src/shop/shipping/Invoice.java Invoice.total",
                "s3",
                "exact",
            ),
            Not("src/shop/billing/Invoice.java Invoice.total", "s3", ""),
            Has(
                "src/shop/shipping/Invoice.java Invoice.total",
                "s4",
                "exact",
            ),
            Not("src/shop/billing/Invoice.java Invoice.total", "s4", ""),
            Has("src/shop/billing/Invoice.java Invoice.amount", "fb", ""),
            Not("src/shop/billing/Invoice.java Invoice.amount", "fs", ""),
            Has("src/shop/shipping/Invoice.java Invoice.amount", "fs", ""),
            Not("src/shop/shipping/Invoice.java Invoice.amount", "fb", ""),
            Has("src/shop/billing/Invoice.java Invoice.MAX", "cb", ""),
            Not("src/shop/billing/Invoice.java Invoice.MAX", "cs", ""),
            Has("src/shop/shipping/Invoice.java Invoice.MAX", "cs", ""),
            Not("src/shop/shipping/Invoice.java Invoice.MAX", "cb", ""),
            Has("Logger.info", "own", "exact"),
            Not("Logger.info", "lib", ""),
        ],
    },
    Case {
        lang: "csharp-same-named-classes",
        files: &[
            (
                "Billing/Invoice.cs",
                r##"namespace Acme.Billing
{
    public class Invoice
    {
        public int Total() => 1;
        public static Invoice Parse(string s) => new Invoice();
    }
}
"##,
            ),
            (
                "Shipping/Invoice.cs",
                r##"namespace Acme.Shipping
{
    public class Invoice
    {
        public int Total() => 2;
        public static Invoice Parse(string s) => new Invoice();
    }
}
"##,
            ),
            (
                "Shipping/Factory.cs",
                r##"namespace Acme.Shipping
{
    public static class Factory
    {
        public static Invoice Make() => new Invoice();
    }
}
"##,
            ),
            (
                "App/Checkout.cs",
                r##"using System.Collections.Generic;
using Acme.Billing;
using Ship = Acme.Shipping;
namespace Acme.App
{
    public class Checkout
    {
        private readonly Invoice _bill = new Invoice();
        private Ship.Invoice _parcel = new Ship.Invoice();
        public int Run(List<Ship.Invoice> list)
        {
            int n = _bill.Total(); // b1
            n += _parcel.Total(); // s1
            n += Ship.Factory.Make().Total(); // s2
            n += Ship.Invoice.Parse("x").Total(); // s3
            foreach (var i in list) n += i.Total(); // s4
            n += Invoice.Parse("y").Total(); // b2
            return n;
        }
    }
}
"##,
            ),
        ],
        checks: &[
            Has("Billing/Invoice.cs Invoice.Total", "b1", "exact"),
            Not("Shipping/Invoice.cs Invoice.Total", "b1", ""),
            Has("Billing/Invoice.cs Invoice.Total", "b2", "exact"),
            Not("Shipping/Invoice.cs Invoice.Total", "b2", ""),
            Has("Shipping/Invoice.cs Invoice.Total", "s1", "exact"),
            Not("Billing/Invoice.cs Invoice.Total", "s1", ""),
            Has("Shipping/Invoice.cs Invoice.Total", "s2", "exact"),
            Not("Billing/Invoice.cs Invoice.Total", "s2", ""),
            Has("Shipping/Invoice.cs Invoice.Total", "s3", "exact"),
            Not("Billing/Invoice.cs Invoice.Total", "s3", ""),
            Has("Shipping/Invoice.cs Invoice.Total", "s4", "exact"),
            Not("Billing/Invoice.cs Invoice.Total", "s4", ""),
        ],
    },
    Case {
        lang: "python-same-named-classes",
        files: &[
            ("shop/__init__.py", r##""##),
            ("shop/billing/__init__.py", r##""##),
            (
                "shop/billing/store.py",
                r##"class Store:
    def save(self, tag: str) -> None:
        print("billing", tag)

    def flush(self) -> int:
        return 0
"##,
            ),
            (
                "shop/main.py",
                r##"from shop.billing.store import Store
from shop.shipping import store as shipping
from shop.shipping.store import open_store


class Checkout:
    def __init__(self) -> None:
        self.store = Store()

    def go(self, s: Store, t: shipping.Store) -> None:
        self.store.save("p1")
        s.save("p2")
        t.save("q1")
        shipping.Store().save("q2")
        open_store().save("q3")
        opened = open_store()
        opened.save("q4")
        Store().save("p3")
        self.store.flush()
"##,
            ),
            ("shop/shipping/__init__.py", r##""##),
            (
                "shop/shipping/store.py",
                r##"class Store:
    def save(self, tag: str) -> None:
        print("shipping", tag)


def open_store() -> "Store":
    return Store()
"##,
            ),
        ],
        checks: &[
            Has("shop/billing/store.py Store.save", "p1", "exact"),
            Not("shop/shipping/store.py Store.save", "p1", ""),
            Has("shop/billing/store.py Store.save", "p2", "exact"),
            Not("shop/shipping/store.py Store.save", "p2", ""),
            Has("shop/billing/store.py Store.save", "p3", "exact"),
            Not("shop/shipping/store.py Store.save", "p3", ""),
            Has("shop/shipping/store.py Store.save", "q1", "exact"),
            Not("shop/billing/store.py Store.save", "q1", ""),
            Has("shop/shipping/store.py Store.save", "q2", "exact"),
            Not("shop/billing/store.py Store.save", "q2", ""),
            Has("shop/shipping/store.py Store.save", "q3", "exact"),
            Not("shop/billing/store.py Store.save", "q3", ""),
            Has("shop/shipping/store.py Store.save", "q4", "exact"),
            Not("shop/billing/store.py Store.save", "q4", ""),
        ],
    },
    Case {
        lang: "go-same-named-types",
        files: &[
            (
                "app/app.go",
                r##"package app

import (
	"example.com/go2/billing"
	ship "example.com/go2/shipping"
)

type App struct {
	bill *billing.Client
	ship *ship.Client
}

func (a *App) Run(c *billing.Client) {
	a.bill.Send("p1")
	a.ship.Send("q1")
	c.Send("p2")
	billing.New().Send("p3")
	s := ship.New("dhl")
	s.Send("q2")
	b := billing.New()
	_ = b.Send("p4")
}
"##,
            ),
            (
                "billing/client.go",
                r##"package billing

type Client struct{}

func New() *Client { return &Client{} }

func (c *Client) Send(tag string) error { return nil }
"##,
            ),
            (
                "go.mod",
                r##"module example.com/go2

go 1.22
"##,
            ),
            (
                "shipping/client.go",
                r##"package shipping

type Client struct{ Carrier string }

func New(carrier string) *Client { return &Client{Carrier: carrier} }

func (c *Client) Send(tag string) error { return nil }
"##,
            ),
        ],
        checks: &[
            Has("billing/client.go Client.Send", "p1", "exact"),
            Not("shipping/client.go Client.Send", "p1", ""),
            Has("billing/client.go Client.Send", "p2", "exact"),
            Not("shipping/client.go Client.Send", "p2", ""),
            Has("billing/client.go Client.Send", "p3", "exact"),
            Not("shipping/client.go Client.Send", "p3", ""),
            Has("billing/client.go Client.Send", "p4", "exact"),
            Not("shipping/client.go Client.Send", "p4", ""),
            Has("shipping/client.go Client.Send", "q1", "exact"),
            Not("billing/client.go Client.Send", "q1", ""),
            Has("shipping/client.go Client.Send", "q2", "exact"),
            Not("billing/client.go Client.Send", "q2", ""),
        ],
    },
    // A composite literal's package qualifier picks its twin.
    Case {
        lang: "go-twin-composite-literal",
        files: &[
            (
                "app/app.go",
                r##"package app

import (
	"example.com/m/a"
	"example.com/m/b"
)

func Run() {
	x := &a.Client{}
	x.Send("p1")
	y := &b.Client{}
	y.Send("q1")
	u := a.Client{}
	u.Send("p2")
	(&b.Client{}).Send("q2")
}
"##,
            ),
            (
                "a/a.go",
                "package a\n\ntype Client struct{}\n\nfunc (c *Client) Send(tag string) error { return nil }\n",
            ),
            (
                "b/b.go",
                "package b\n\ntype Client struct{}\n\nfunc (c *Client) Send(tag string) error { return nil }\n",
            ),
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
        ],
        checks: &[
            Has("a/a.go Client.Send", "p1", "exact"),
            Not("b/b.go Client.Send", "p1", ""),
            Has("a/a.go Client.Send", "p2", "exact"),
            Not("b/b.go Client.Send", "p2", ""),
            Has("b/b.go Client.Send", "q1", "exact"),
            Not("a/a.go Client.Send", "q1", ""),
            Has("b/b.go Client.Send", "q2", "exact"),
            Not("a/a.go Client.Send", "q2", ""),
        ],
    },
    Case {
        lang: "go-embedded-interface-and-unknown-receivers",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "store/store.go",
                "package store\n\ntype Reader interface {\n\tFetch(id int) string\n}\n\ntype Store interface {\n\tReader\n}\n",
            ),
            (
                "app/app.go",
                "package app\n\nimport (\n\t\"encoding/json\"\n\t\"example.com/m/store\"\n)\n\ntype Inv struct{ st store.Store }\n\nfunc (i *Inv) Find(id int) string { return i.st.Fetch(id) }\n\nfunc Load(b []byte) string {\n\tvar v map[string]store.Reader\n\t_ = json.Unmarshal(b, &v)\n\treturn pick(v).Fetch(1)\n}\n",
            ),
            (
                "app/cache.go",
                "package app\n\nimport \"example.com/m/store\"\n\ntype Cached struct{ store.Store }\n\nfunc (c *Cached) Get(id int) string { return c.Store.Fetch(id) }\n",
            ),
        ],
        checks: &[
            Has("Reader.Fetch", "i.st.Fetch(id)", "exact"),
            Has(
                "Reader.Fetch",
                "pick(v).Fetch(1)",
                "probable: receiver of unknown type",
            ),
            Has("Reader.Fetch", "c.Store.Fetch(id)", "exact"),
        ],
    },
    Case {
        lang: "rust-unknown-receiver-listed",
        files: &[(
            "src/lib.rs",
            "pub struct Ledger;\n\nimpl Ledger {\n    pub fn settle_all(&self) {}\n}\n\npub fn run(s: &str) {\n    let l = serde_json::from_str(s).unwrap();\n    l.settle_all();\n}\n",
        )],
        checks: &[Has(
            "Ledger.settle_all",
            "l.settle_all()",
            "probable: receiver of unknown type",
        )],
    },
    Case {
        lang: "go-library-supertype-and-twin-package",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "rd/rd.go",
                "package rd\n\ntype Reader interface {\n\tRead() string\n}\n",
            ),
            (
                "other/other.go",
                "package other\n\ntype Reader interface {\n\tRead() string\n}\n\ntype Store interface {\n\tReader\n}\n",
            ),
            (
                "app/app.go",
                "package app\n\nimport (\n\t\"io\"\n\n\t\"example.com/m/other\"\n)\n\ntype Buf struct {\n\tio.Reader\n}\n\nfunc f(b Buf, p []byte) {\n\tb.Read(p)\n}\n\nfunc use(s other.Store) {\n\ts.Read()\n}\n",
            ),
        ],
        checks: &[
            // `io.Reader` takes an argument the repo's `Read()` does not: a weak row at most.
            Has("rd/rd.go Reader.Read", "b.Read(p)", "[probable:"),
            Not("rd/rd.go Reader.Read", "b.Read(p)", "[hierarchy:"),
            // `other.Store` embeds its own package's `Reader`, not `rd`'s.
            Not("rd/rd.go Reader.Read", "s.Read()", "[hierarchy:"),
            Has("other/other.go Reader.Read", "s.Read()", "[exact:"),
        ],
    },
    Case {
        lang: "go-bare-call-receiver-name-and-new",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "event/event.go",
                "package event\n\ntype Event struct{ Name string }\n\nfunc New(name string) *Event { return &Event{Name: name} }\n",
            ),
            (
                "queue/queue.go",
                "package queue\n\ntype Buffer struct{ Flushes int }\n\nfunc (b *Buffer) Flush() { b.Flushes++ }\n\nfunc New() *Buffer { return &Buffer{} }\n",
            ),
            (
                "queue/make.go",
                "package queue\n\nfunc Make() *Buffer {\n\tq := New()\n\treturn q\n}\n",
            ),
            (
                "app/app.go",
                "package app\n\nimport (\n\t\"example.com/m/event\"\n\t\"example.com/m/queue\"\n)\n\nfunc Run() {\n\te := event.New(\"e1\")\n\t_ = e\n\tbuf := new(queue.Buffer)\n\tbuf.Flush()\n}\n",
            ),
        ],
        checks: &[
            Has("event/event.go New", "event.New(\"e1\")", "exact"),
            Not("event/event.go New", "q := New()", ""),
            Has("Buffer.Flushes", "b.Flushes++", "exact"),
            Has("Buffer.Flush", "buf.Flush()", "exact: Buffer"),
        ],
    },
    Case {
        lang: "rust-rules-same-named-in-modules",
        files: &[
            ("src/lib.rs", "mod billing;\nmod shipping;\nmod app;\n"),
            (
                "src/billing/mod.rs",
                "pub struct Client;\nimpl Client {\n    pub fn send(&self) {}\n}\n",
            ),
            (
                "src/shipping/mod.rs",
                "pub struct Client;\nimpl Client {\n    pub fn send(&self) {}\n}\n",
            ),
            (
                "src/app.rs",
                r#"use crate::billing::Client;
use crate::shipping::Client as ShipClient;

fn run(b: Client, sc: ShipClient) {
    b.send();
    sc.send();
}
"#,
            ),
        ],
        checks: &[
            Has("Client.send", "b.send()", "exact: src.billing.mod.Client"),
            Has("Client.send", "sc.send()", "exact: src.shipping.mod.Client"),
            Not("Client.send", "b.send()", "shipping"),
        ],
    },
    Case {
        lang: "rust-rules-library-vs-repo-type",
        files: &[
            ("src/lib.rs", "mod logger;\nmod app;\n"),
            (
                "src/logger.rs",
                "pub struct Logger;\nimpl Logger {\n    pub fn log(&self) {}\n}\n",
            ),
            (
                "src/app.rs",
                r#"use crate::logger::Logger as Mine;
use log_lib::Logger;

fn run(l: Logger, m: Mine) {
    l.log();
    m.log();
}
"#,
            ),
        ],
        checks: &[
            Not("Logger.log", "l.log()", ""),
            Has("Logger.log", "m.log()", "exact: Logger"),
        ],
    },
    Case {
        lang: "rust-rules-aliased-reexport",
        files: &[
            (
                "src/lib.rs",
                "mod repo;\nmod app;\npub use crate::repo::Repo as Store;\n",
            ),
            (
                "src/repo.rs",
                "pub struct Repo;\nimpl Repo {\n    pub fn save(&self) {}\n}\npub struct Other;\nimpl Other {\n    pub fn save(&self) {}\n}\n",
            ),
            (
                "src/app.rs",
                "use crate::Store;\nuse crate::repo::Other;\n\nfn run(s: Store, o: Other) {\n    s.save();\n    o.save();\n}\n",
            ),
        ],
        checks: &[
            Has("Repo.save", "s.save()", "Repo"),
            Not("Repo.save", "o.save()", ""),
            Has("Other.save", "o.save()", "exact: Other"),
            Not("Other.save", "s.save()", ""),
        ],
    },
    Case {
        lang: "rust-rules-trait-default-method",
        files: &[(
            "src/lib.rs",
            r#"pub trait Greet {
    fn hi(&self) {}
}
pub struct Dog;
impl Greet for Dog {}
pub struct Cat;
impl Greet for Cat {
    fn hi(&self) {}
}
fn run(d: Dog, c: Cat) {
    d.hi();
    c.hi();
}
"#,
        )],
        checks: &[
            Has("Greet.hi", "d.hi()", "Dog"),
            Not("Greet.hi", "c.hi()", "exact"),
            Has("Cat.hi", "c.hi()", "exact: Cat"),
            Not("Cat.hi", "d.hi()", ""),
        ],
    },
    Case {
        lang: "rust-spec-supertraits",
        files: &[(
            "src/lib.rs",
            r#"pub trait Shape {
    fn area(&self) -> f64;
}
pub trait Named: Shape {
    fn name(&self) -> String {
        String::new()
    }
}
pub trait Solid: Shape {
    fn volume(&self) -> f64 {
        self.area() // s-self
    }
}
pub struct Circle;
pub struct Square;
impl Shape for Circle {
    fn area(&self) -> f64 {
        1.0
    }
}
impl Shape for Square {
    fn area(&self) -> f64 {
        2.0
    }
}
impl Named for Circle {}
pub fn bound<T: Named>(x: &T) -> f64 {
    x.area() // s-bound
}
"#,
        )],
        checks: &[
            Has("Shape.area", "// s-bound", "hierarchy"),
            Has("Square.area", "// s-bound", "probable"),
            Has("Shape.area", "// s-self", "hierarchy"),
            Has("Square.area", "// s-self", "probable"),
            Has("Circle.area", "// s-bound", "probable"),
            Not("Shape.area", "// s-bound", "exact"),
        ],
    },
    Case {
        lang: "rust-spec-std-supertrait",
        files: &[(
            "src/lib.rs",
            r#"pub trait Flag: Debug {
    fn n(&self) {}
}
pub struct Debug;
impl Flag for Debug {}
pub fn go(x: &dyn Other) {
    x.n(); // z-call
}
"#,
        )],
        checks: &[Not("Debug.n", "// z-call", "")],
    },
    Case {
        lang: "rust-std-trait-impl-edge",
        files: &[(
            "src/lib.rs",
            r#"pub struct Error;
impl Error {
    pub fn from_x() {}
}
pub struct CmdError;
impl std::error::Error for CmdError {}
impl CmdError {
    pub fn from_x() {}
}
pub fn go() {
    CmdError::from_x(); // z-call
}
"#,
        )],
        checks: &[Not("Error.from_x", "// z-call", "")],
    },
    Case {
        lang: "rust-repo-trait-impl-edge",
        files: &[(
            "src/lib.rs",
            r#"pub trait Shape {
    fn area(&self) {}
}
pub struct Sq;
impl Shape for Sq {}
pub fn go(s: &dyn Shape) {
    s.area(); // z-call
}
"#,
        )],
        checks: &[Has("Shape.area", "// z-call", "")],
    },
    Case {
        lang: "rust-spec-ufcs-call",
        files: &[(
            "src/lib.rs",
            r#"pub trait Label {
    fn name(&self) {}
}
pub trait Tag {
    fn name(&self) {}
}
pub struct Order;
impl Label for Order {
    fn name(&self) {}
}
impl Tag for Order {
    fn name(&self) {}
}
pub fn run(o: &Order) {
    Label::name(o); // u-trait
    <Order as Tag>::name(o); // u-qself
}
pub fn local() {
    let o = Order;
    Tag::name(&o); // u-ref
}
pub fn method(s: &dyn Label, o: &Order) {
    s.name(o); // u-method
}
"#,
        )],
        checks: &[
            Has("Order.name", "// u-trait", "exact: Order"),
            Has("Order.name", "// u-ref", "exact: Order"),
            Has("Order.name", "// u-qself", "exact: Order"),
            Has("Label.name", "// u-trait", "hierarchy"),
            Has("Tag.name", "// u-ref", "hierarchy"),
            Not("Tag.name", "// u-trait", "exact"),
            Not("Order.name", "// u-method", "exact"),
        ],
    },
    Case {
        lang: "rust-spec-bound-assoc-fn",
        files: &[(
            "src/lib.rs",
            r#"pub struct Order(pub u32);
pub struct Invoice;
impl Default for Order {
    fn default() -> Order {
        Order(2)
    }
}
impl Default for Invoice {
    fn default() -> Invoice {
        Invoice
    }
}
pub trait Mk {
    fn mk() -> Self;
}
impl Mk for Order {
    fn mk() -> Order {
        Order(1)
    }
}
pub fn make<T: Default>() -> T {
    T::default() // a-std
}
pub fn make2<T: Mk>() -> T {
    T::mk() // a-repo
}
"#,
        )],
        checks: &[
            Has("Order.default", "// a-std", "probable"),
            Has("Invoice.default", "// a-std", "probable"),
            Has("Mk.mk", "// a-repo", "hierarchy"),
            Has("Order.mk", "// a-repo", "hierarchy"),
            Not("Order.default", "// a-std", "exact"),
            Not("Order.default", "// a-repo", ""),
        ],
    },
    Case {
        lang: "rust-spec-trait-dispatch",
        files: &[(
            "src/lib.rs",
            r#"pub trait Shape {
    fn area(&self) -> f64;
    fn describe(&self) {
        self.area(); // d-self
    }
}
pub struct Circle;
pub struct Square;
impl Shape for Circle {
    fn area(&self) -> f64 { 1.0 }
}
impl Shape for Square {
    fn area(&self) -> f64 { 2.0 }
    fn describe(&self) {}
}
pub struct Order;
impl Order {
    pub fn area(&self) -> f64 { 3.0 }
}
fn bound<T: Shape>(x: &T) { x.area(); } // d-bound
fn clause<T>(x: &T) where T: Shape { x.area(); } // d-where
fn obj(x: &dyn Shape) { x.area(); } // d-dyn
fn boxed(x: Box<dyn Shape>) { x.area(); } // d-box
fn arg(x: impl Shape) { x.area(); } // d-impl
fn make() -> impl Shape { Circle }
fn shadow<Order: Shape>(o: Order) { o.area(); } // d-shadow
fn run() {
    make().area(); // d-ret
    let b: Box<dyn Shape> = Box::new(Square);
    b.area(); // d-let-box
    let r: &dyn Shape = &Circle;
    r.area(); // d-let-ref
    Shape::area(&Circle); // d-path
    Circle.area(); // d-concrete
    Circle.describe(); // d-default
    Order.area(); // d-inherent
}
"#,
        )],
        checks: &[
            Has(
                "Shape.area",
                "// d-self",
                "hierarchy: Shape via hierarchy (this/self)",
            ),
            Has(
                "Shape.area",
                "// d-bound",
                "hierarchy: Shape via hierarchy (param)",
            ),
            Has(
                "Shape.area",
                "// d-where",
                "hierarchy: Shape via hierarchy (param)",
            ),
            Has(
                "Shape.area",
                "// d-dyn",
                "hierarchy: Shape via hierarchy (param)",
            ),
            Has(
                "Shape.area",
                "// d-box",
                "hierarchy: Shape via hierarchy (param)",
            ),
            Has(
                "Shape.area",
                "// d-impl",
                "hierarchy: Shape via hierarchy (param)",
            ),
            Has(
                "Shape.area",
                "// d-shadow",
                "hierarchy: Shape via hierarchy (param)",
            ),
            Has(
                "Shape.area",
                "// d-ret",
                "hierarchy: Shape via hierarchy (inferred via make())",
            ),
            Has(
                "Shape.area",
                "// d-let-box",
                "hierarchy: Shape via hierarchy (local)",
            ),
            Has(
                "Shape.area",
                "// d-let-ref",
                "hierarchy: Shape via hierarchy (local)",
            ),
            Has(
                "Shape.area",
                "// d-path",
                "hierarchy: Circle via hierarchy (static)",
            ),
            Not("Shape.area", "// d-bound", "exact"),
            Has(
                "Shape.area",
                "// d-concrete",
                "hierarchy: Circle via hierarchy (static)",
            ),
            Has("Circle.area", "// d-concrete", "exact: Circle (static)"),
            Has(
                "Circle.area",
                "// d-bound",
                "hierarchy: Shape via hierarchy (param)",
            ),
            Has("Shape.describe", "// d-default", "exact: Circle (static)"),
            Has("Order.area", "// d-inherent", "exact: Order"),
            Not("Order.area", "// d-dyn", ""),
        ],
    },
    Case {
        lang: "rust-spec-match-patterns",
        files: &[(
            "src/lib.rs",
            r#"pub struct Order(pub u32);
impl Order {
    pub fn total(&self) -> u32 { self.0 }
    pub fn bump(&mut self) {}
}
pub struct Invoice;
impl Invoice {
    pub fn total(&self) -> u32 { 0 }
}
pub enum Event {
    Created { order: Order },
    Paid(Order, Invoice),
    Refund(Invoice),
}
pub struct Pair {
    pub order: Order,
    pub invoice: Invoice,
}
impl Event {
    fn self_match(&self) {
        match self {
            Self::Created { order } => {
                order.total(); // p-self-variant
            }
            _ => {}
        }
    }
}
fn handle(ev: Event) {
    match ev {
        Event::Created { order } => {
            order.total(); // p-struct
        }
        Event::Paid(o, inv) => {
            inv.total(); // p-tuple-struct
            o.total(); // p-tuple-first
        }
        Event::Refund(i) => {
            let _ = i;
        }
    }
}
fn by_ref(ev: &Event) -> u32 {
    if let Event::Created { order: o } = ev {
        o.total(); // p-default-binding
    }
    match ev {
        Event::Created { order: x } | Event::Paid(x, _) => x.total(), // p-or-order
        Event::Refund(r) => r.total(), // p-or-refund
    }
}
fn extra(ev: Event) {
    let whole @ Order(_) = Order(9);
    whole.total(); // p-at
    if let Some(Pair { invoice: inv, .. }) = Some(Pair { order: Order(1), invoice: Invoice }) {
        inv.total(); // p-nested
    }
    let Pair { order: ref mut om, ref invoice } = Pair { order: Order(2), invoice: Invoice };
    om.bump(); // p-binding-mut
    invoice.total(); // p-binding-ref
    let Some(found) = Some(Invoice) else { return };
    found.total(); // p-let-else
    if let Event::Paid(o, inv) = ev {
        let _ = (o, inv);
    } else {
        let inv = Order(0);
        inv.total(); // p-else-scope
    }
}
"#,
        )],
        checks: &[
            Has("Order.total", "// p-struct", "exact"),
            Not("Invoice.total", "// p-struct", ""),
            Has("Invoice.total", "// p-tuple-struct", "exact"),
            Not("Order.total", "// p-tuple-struct", ""),
            Has("Order.total", "// p-tuple-first", "exact"),
            Not("Invoice.total", "// p-tuple-first", ""),
            Has("Order.total", "// p-default-binding", "exact"),
            Not("Invoice.total", "// p-default-binding", ""),
            Has("Order.total", "// p-or-order", "exact"),
            Not("Invoice.total", "// p-or-order", ""),
            Has("Invoice.total", "// p-or-refund", "exact"),
            Not("Order.total", "// p-or-refund", ""),
            Has("Order.total", "// p-at", "exact"),
            Not("Invoice.total", "// p-at", ""),
            Has("Invoice.total", "// p-nested", "exact"),
            Not("Order.total", "// p-nested", ""),
            Has("Order.total", "// p-self-variant", "exact"),
            Not("Invoice.total", "// p-self-variant", ""),
            Has("Order.bump", "// p-binding-mut", "exact"),
            Has("Invoice.total", "// p-binding-ref", "exact"),
            Not("Order.total", "// p-binding-ref", ""),
            Has("Invoice.total", "// p-let-else", "exact"),
            Not("Order.total", "// p-let-else", ""),
            Has("Order.total", "// p-else-scope", "exact"),
            Not("Invoice.total", "// p-else-scope", ""),
        ],
    },
    Case {
        lang: "rust-spec-tuple-slice-patterns",
        files: &[(
            "src/lib.rs",
            r#"pub struct Order(pub u32);
impl Order { pub fn total(&self) -> u32 { self.0 } }
pub struct Invoice;
impl Invoice { pub fn total(&self) -> u32 { 0 } }
pub struct Holder { pub t: (Order, Invoice) }
pub fn run(h: Holder) {
    let (a, _b) = (Invoice, Order(6));
    a.total(); // p-tuple
    let ((_x, _), y) = ((Order(7), 0), Invoice);
    y.total(); // p-nested
    let (c, d): (Invoice, Order) = (Invoice, Order(1));
    d.total(); // p-dtyped
    c.total(); // p-ctyped
    let list = [Order(1), Order(2), Order(3)];
    if let [_first, .., last] = &list {
        last.total(); // p-slice
    }
    let pairs = vec![(Invoice, Order(4))];
    pairs.iter().for_each(|(_i, o)| {
        o.total(); // p-closure
    });
    match Some(Order(8)) {
        Some(x) => x.total(), // p-some
        None => 0,
    };
    h.t.0.total(); // p-index-0
    h.t.1.total(); // p-index-1
}
"#,
        )],
        checks: &[
            Has("Invoice.total", "// p-tuple", "exact"),
            Not("Order.total", "// p-tuple", ""),
            Has("Invoice.total", "// p-nested", "exact"),
            Has("Order.total", "// p-dtyped", "exact"),
            Not("Invoice.total", "// p-dtyped", ""),
            Has("Invoice.total", "// p-ctyped", "exact"),
            Has("Order.total", "// p-slice", "exact"),
            Not("Invoice.total", "// p-slice", ""),
            Has("Order.total", "// p-closure", "exact"),
            Not("Invoice.total", "// p-closure", ""),
            Has("Order.total", "// p-some", "exact"),
            Has("Order.total", "// p-index-0", "exact"),
            Has("Invoice.total", "// p-index-1", "exact"),
        ],
    },
    Case {
        lang: "rust-spec-assoc-for",
        files: &[(
            "src/lib.rs",
            r#"pub struct Order(pub u32);
impl Order { pub fn total(&self) -> u32 { self.0 } }
pub struct Invoice;
impl Invoice { pub fn total(&self) -> u32 { 0 } }
pub struct OrderIter(pub u32);
impl Iterator for OrderIter {
    type Item = Order;
    fn next(&mut self) -> Option<Self::Item> { None }
}
pub struct Orders(pub u32);
impl IntoIterator for Orders {
    type Item = Order;
    type IntoIter = OrderIter;
    fn into_iter(self) -> OrderIter { OrderIter(self.0) }
}
pub trait Make {
    type Output;
    fn make(&self) -> Self::Output;
}
pub struct OrderMaker;
impl Make for OrderMaker {
    type Output = Order;
    fn make(&self) -> Order { Order(7) }
}
pub struct InvoiceMaker;
impl Make for InvoiceMaker {
    type Output = Invoice;
    fn make(&self) -> Self::Output { Invoice }
}
pub fn via_bound<M: Make<Output = Order>>(m: &M) -> u32 {
    m.make().total() // g-proj
}
pub fn out<M: Make>(m: &M) -> M::Output { m.make() }
pub fn proj<I: Iterator>(mut i: I) -> Option<<I as Iterator>::Item> {
    i.next() // g-bound
}
pub fn run(mut it: OrderIter, iters: Vec<OrderIter>, s: &str) {
    let o = it.next().unwrap();
    o.total(); // g-item
    InvoiceMaker.make().total(); // g-self-out
    for o in Orders(2) { // g-for
        o.total(); // g-for-elem
    }
    for _i in iters {} // g-vec
    for _c in s.chars() {} // g-untyped
    out(&InvoiceMaker).total(); // g-out
    proj(OrderIter(1)).unwrap().total(); // g-qproj
    OrderIter(2).map(|o| o.total()).count(); // g-map
}
"#,
        )],
        checks: &[
            Has("Order.total", "// g-item", "exact"),
            Not("Invoice.total", "// g-item", ""),
            Has("Invoice.total", "// g-self-out", "exact"),
            Has("Order.total", "// g-proj", "exact"),
            Not("Invoice.total", "// g-proj", ""),
            Has("OrderIter.next", "let o = it.next()", "exact"),
            Has("Orders.into_iter", "// g-for", "exact"),
            Has("OrderIter.next", "// g-for", "exact"),
            Has("Order.total", "// g-for-elem", "exact"),
            Not("Invoice.total", "// g-for-elem", ""),
            Not("OrderIter.next", "// g-vec", ""),
            Not("OrderIter.next", "// g-untyped", ""),
            Has("Order.total", "// g-map", "exact"),
            Has("OrderIter.next", "// g-map", "probable"),
            Not("Invoice.total", "// g-map", ""),
            Not("OrderIter.next", "// g-map", "exact"),
            Has("Invoice.total", "// g-out", "exact"),
            Not("Order.total", "// g-out", ""),
            Has("Order.total", "// g-qproj", "exact"),
            Not("Invoice.total", "// g-qproj", ""),
            Has("OrderIter.next", "// g-bound", "hierarchy"),
            Not("OrderIter.next", "// g-bound", "exact"),
        ],
    },
    Case {
        lang: "rust-spec-deref",
        files: &[(
            "src/lib.rs",
            r#"use std::ops::{Deref, DerefMut};
use std::rc::Rc;
pub struct Repo {
    pub name: String,
}
impl Repo {
    pub fn save(&self) {}
    pub fn rename(&mut self) {}
    pub fn id(&self) -> u32 { 1 }
}
pub struct Wrapper(pub Repo);
impl Deref for Wrapper {
    type Target = Repo;
    fn deref(&self) -> &Repo { &self.0 }
}
impl DerefMut for Wrapper {
    fn deref_mut(&mut self) -> &mut Repo { &mut self.0 }
}
impl Wrapper {
    pub fn id(&self) -> u32 { 2 }
}
pub struct Outer(pub Wrapper);
impl Deref for Outer {
    type Target = Wrapper;
    fn deref(&self) -> &Wrapper { &self.0 }
}
pub trait Shape {
    fn area(&self) -> u32;
}
pub struct Square;
impl Shape for Square {
    fn area(&self) -> u32 { 1 }
}
pub struct Circle;
impl Shape for Circle {
    fn area(&self) -> u32 { 2 }
}
pub fn takes(_: &Repo) {}
pub fn repo() -> Repo { Repo { name: String::new() } }
pub fn by_ref(r: &Wrapper) -> u32 {
    r.save(); // d-ref
    (*r).id() // d-ref-star
}
pub fn main2() {
    let mut w = Wrapper(repo());
    w.save(); // d-save
    w.rename(); // d-rename
    w.id(); // d-own
    (*w).id(); // d-star
    w.name.len(); // d-field
    w.name = String::from("n"); // d-assign
    takes(&w); // d-coerce
    takes(&repo()); // d-same
    let alias = &w;
    (*alias).id(); // d-alias
    let o = Outer(Wrapper(repo()));
    o.save(); // d-two
    o.id(); // d-stop
    let b = Box::new(repo());
    b.save(); // d-box
    let shared = Rc::new(Wrapper(repo()));
    shared.save(); // d-rc
    shared.id(); // d-rc-own
    let c: Box<dyn Shape> = Box::new(Square);
    c.area(); // d-dyn
}
"#,
        )],
        checks: &[
            Has("Repo.save", "// d-save", "exact"),
            Has("Wrapper.deref", "// d-save", "exact"),
            Not("Wrapper.deref_mut", "// d-save", ""),
            Has("Repo.rename", "// d-rename", "exact"),
            Has("Wrapper.deref_mut", "// d-rename", "exact"),
            Not("Wrapper.deref", "// d-rename", ""),
            Not("Wrapper.deref", "// d-own", ""),
            Not("Wrapper.deref_mut", "// d-own", ""),
            Has("Repo.id", "// d-star", "exact"),
            Has("Wrapper.deref", "// d-star", "exact"),
            Not("Wrapper.id", "// d-star", ""),
            Has("Wrapper.deref", "// d-field", "probable"),
            Not("Wrapper.deref", "// d-field", "exact"),
            Has("Wrapper.deref_mut", "// d-assign", "exact"),
            Not("Wrapper.deref", "// d-assign", ""),
            Has("Outer.deref", "// d-two", "exact"),
            Has("Wrapper.deref", "// d-two", "exact"),
            Has("Wrapper.id", "// d-stop", "exact"),
            Not("Wrapper.deref", "// d-stop", ""),
            Not("Repo.id", "// d-stop", ""),
            Has("Wrapper.deref", "// d-ref", "exact"),
            Has("Wrapper.id", "// d-ref-star", "exact"),
            Not("Wrapper.deref", "// d-ref-star", ""),
            Not("Repo.id", "// d-ref-star", ""),
            Has("Wrapper.deref", "// d-alias", "probable"),
            Not("Wrapper.deref", "// d-alias", "exact"),
            Not("Repo.id", "// d-alias", ""),
            NoOut("main2", "deref()"),
            Has("Repo.save", "// d-box", "exact"),
            Not("Wrapper.deref", "// d-box", ""),
            Has("Repo.save", "// d-rc", "exact"),
            Has("Wrapper.deref", "// d-rc", "exact"),
            Has("Wrapper.id", "// d-rc-own", "exact"),
            Not("Repo.id", "// d-rc-own", ""),
            Has("Shape.area", "// d-dyn", "hierarchy"),
            Not("Square.area", "// d-dyn", "exact"),
            Has("Wrapper.deref", "// d-coerce", "exact"),
            Not("Wrapper.deref", "// d-same", ""),
            Not("Wrapper.deref_mut", "// d-coerce", ""),
        ],
    },
    Case {
        lang: "rust-spec-inference",
        files: &[(
            "src/lib.rs",
            r#"pub struct Order(pub u32);
impl Order {
    pub fn new() -> Order { Order(0) }
    pub fn total(&self) -> u32 { self.0 }
}
impl Default for Order {
    fn default() -> Order { Order(1) }
}
pub struct Invoice;
impl Invoice {
    pub fn total(&self) -> u32 { 0 }
}
impl Default for Invoice {
    fn default() -> Invoice { Invoice }
}
pub struct Cents(pub u32);
impl From<Cents> for Order {
    fn from(c: Cents) -> Order { Order(c.0) }
}
impl From<Cents> for Invoice {
    fn from(_: Cents) -> Invoice { Invoice }
}
pub struct Boxed<T>(pub T);
impl<T> Boxed<T> {
    pub fn get(&self) -> &T { &self.0 }
}
fn use_order(_: &Order) {}
fn make<T: Default>() -> T { T::default() }
pub fn build() -> Vec<Order> {
    let mut out = Vec::new();
    out.push(Default::default()); // i-ret
    out
}
pub fn run(flag: bool, n: u32) {
    let mut v = Vec::new();
    v.push(Order(1));
    v[0].total(); // i-push
    let x = Default::default(); // i-later
    use_order(&x);
    x.total(); // i-later-use
    let _y: Invoice = Default::default(); // i-annot
    let _f: Order = From::from(Cents(2)); // i-from
    let o2 = if flag { Order(2) } else { Order(3) };
    o2.total(); // i-if
    let o3 = match n { 0 => Order(4), _ => Order(5) };
    o3.total(); // i-match
    make::<Invoice>().total(); // i-turbofish-1
    make::<Order>().total(); // i-turbofish-2
    Boxed::<Invoice>::get(&Boxed(Invoice)).total(); // i-path-targs
    let _e = Vec::<Order>::new(); // i-vec-targs
    let o4 = if flag { Order(6) } else { return; };
    o4.total(); // i-diverge
}
"#,
        )],
        checks: &[
            Has("Order.default", "// i-ret", "exact"),
            Not("Invoice.default", "// i-ret", ""),
            Has("Order.total", "// i-push", "exact"),
            Not("Invoice.total", "// i-push", ""),
            Has("Invoice.default", "// i-annot", "exact"),
            Not("Order.default", "// i-annot", ""),
            Has("Order.from", "// i-from", "exact"),
            Not("Invoice.from", "// i-from", ""),
            Has("Order.default", "// i-later", "exact"),
            Not("Invoice.default", "// i-later", ""),
            Has("Order.total", "// i-later-use", "exact"),
            Not("Invoice.total", "// i-later-use", ""),
            Has("Order.total", "// i-if", "exact"),
            Not("Invoice.total", "// i-if", ""),
            Has("Order.total", "// i-match", "exact"),
            Has("Order.total", "// i-diverge", "exact"),
            Has("Invoice.total", "// i-turbofish-1", "exact"),
            Not("Order.total", "// i-turbofish-1", ""),
            Has("Order.total", "// i-turbofish-2", "exact"),
            Has("Boxed.get", "// i-path-targs", "exact"),
            Has("Invoice.total", "// i-path-targs", "exact"),
            Not("Order.total", "// i-path-targs", ""),
            Not("Order.new", "// i-vec-targs", ""),
        ],
    },
    Case {
        lang: "rust-spec-operators",
        files: &[(
            "src/lib.rs",
            r#"use std::cmp::Ordering;
use std::ops::{Add, AddAssign, Index, IndexMut, Neg, Not};
#[derive(Clone, Copy)]
pub struct Money(pub i64);
pub struct Ledger(pub Vec<Money>);
pub struct Flag(pub bool);
pub struct Counter(pub u32);
impl Add for Money {
    type Output = Money;
    fn add(self, o: Money) -> Money { Money(self.0 + o.0) }
}
impl AddAssign for Money {
    fn add_assign(&mut self, o: Money) { self.0 += o.0 }
}
impl Neg for Money {
    type Output = Money;
    fn neg(self) -> Money { Money(-self.0) }
}
impl Not for Flag {
    type Output = Flag;
    fn not(self) -> Flag { Flag(!self.0) }
}
impl PartialEq for Money {
    fn eq(&self, o: &Money) -> bool { self.0 == o.0 }
}
impl PartialOrd for Money {
    fn partial_cmp(&self, o: &Money) -> Option<Ordering> { self.0.partial_cmp(&o.0) }
}
impl Index<usize> for Ledger {
    type Output = Money;
    fn index(&self, i: usize) -> &Money { &self.0[i] }
}
impl IndexMut<usize> for Ledger {
    fn index_mut(&mut self, i: usize) -> &mut Money { &mut self.0[i] }
}
impl Counter {
    pub fn index(&self) -> u32 { self.0 }
}
pub fn run(a: Money, b: Money, mut l: Ledger, v: Vec<Counter>, o: Option<Money>) {
    let _s = a + b; // o-add
    let _t = a + b + a; // o-chain
    let mut c = a;
    c += b; // o-assign
    let _n = -a; // o-neg
    let _f = !Flag(true); // o-not
    let _e = a == b; // o-eq
    let _g = a != b; // o-ne
    let _o = a < b; // o-lt
    let _q = o == Some(b); // o-opt
    let _i = l[0]; // o-read
    l[1] = a; // o-index-mut
    l[0] += b; // o-index-add
    let _w = v[0].index(); // o-vec
    let _x = &v[1]; // o-vec2
    let _p = v.len() + 1; // o-prim
}
"#,
        )],
        checks: &[
            Has("Money.add", "// o-add", "exact"),
            Has("Money.add", "// o-chain", "exact"),
            Has("Money.add_assign", "// o-assign", "exact"),
            Not("Money.add", "// o-assign", ""),
            Has("Money.neg", "// o-neg", "exact"),
            Has("Flag.not", "// o-not", "exact"),
            Has("Money.eq", "// o-eq", "exact"),
            Has("Money.eq", "// o-ne", "probable"),
            Not("Money.eq", "// o-ne", "exact"),
            Has("Money.partial_cmp", "// o-lt", "probable"),
            Has("Money.eq", "// o-opt", "probable"),
            Not("Money.eq", "// o-opt", "exact"),
            Not("Money.add", "// o-prim", ""),
            Has("Ledger.index", "// o-read", "exact"),
            Not("Ledger.index_mut", "// o-read", ""),
            Has("Ledger.index_mut", "// o-index-mut", "exact"),
            Not("Ledger.index", "// o-index-mut", ""),
            Has("Ledger.index_mut", "// o-index-add", "exact"),
            Has("Money.add_assign", "// o-index-add", "exact"),
            Has("Counter.index", "// o-vec", "exact"),
            Not("Counter.index", "// o-vec2", ""),
        ],
    },
    Case {
        lang: "rust-spec-macros",
        files: &[(
            "src/lib.rs",
            r#"pub struct Order;
pub struct Invoice;
pub struct Unused;
impl Order {
    pub fn total(&self) {}
    pub fn make() -> Order { Order }
}
impl Invoice {
    pub fn total(&self) {}
    pub fn make() -> Invoice { Invoice }
}
impl Unused {
    pub fn total(&self) {}
}
macro_rules! total_of {
    ($o:expr) => {
        $o.total() // m-body
    };
}
macro_rules! make_via {
    ($t:ty) => {
        <$t>::make()
    };
}
macro_rules! make_fn {
    ($n:ident) => {
        pub fn $n() {}
    };
}
macro_rules! each {
    ($($o:expr),*) => { $( $o.total(); )* };
}
make_fn!(gen_one); // m-def
pub fn run(held: Invoice) {
    total_of!(Order); // m-expr
    total_of!(held); // m-local
    make_via!(Invoice); // m-ty
    each!(Order, Invoice); // m-rep
    total_of!(make_via!(Order)); // m-nested
    gen_one(); // m-call
}
"#,
        )],
        checks: &[
            Has("Order.total", "// m-expr", "exact"),
            Not("Invoice.total", "// m-expr", ""),
            Has("Invoice.total", "// m-local", "exact"),
            Not("Order.total", "// m-local", ""),
            Has("Order.total", "// m-body", "probable"),
            Has("Invoice.total", "// m-body", "probable"),
            Not("Order.total", "// m-body", "exact"),
            Not("Unused.total", "// m-body", ""),
            Has("Invoice.make", "// m-ty", "exact"),
            Not("Order.make", "// m-ty", ""),
            Not("Order.total", "// m-nested", ""),
            Has("Order.total", "// m-rep", "exact"),
            Has("Invoice.total", "// m-rep", "exact"),
            Not("Unused.total", "// m-rep", ""),
            Def("gen_one", "make_fn!(gen_one)"),
            Has("gen_one", "// m-call", "exact"),
        ],
    },
    Case {
        lang: "rust-spec-std-calls",
        files: &[(
            "src/lib.rs",
            r#"use std::fmt;
use std::str::FromStr;
pub struct Cents(pub i64);
pub struct Euros(pub i64);
pub struct Money(pub i64);
impl From<Cents> for Money {
    fn from(c: Cents) -> Money { Money(c.0) }
}
impl From<Euros> for Money {
    fn from(e: Euros) -> Money { Money(e.0) }
}
pub struct MyErr;
impl From<std::num::ParseIntError> for MyErr {
    fn from(_: std::num::ParseIntError) -> MyErr { MyErr }
}
pub struct Guard(pub u8);
impl Drop for Guard {
    fn drop(&mut self) {}
}
pub struct Order;
impl Order {
    pub fn bump(&self) {}
}
impl fmt::Display for Order {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { write!(f, "o") }
}
#[derive(Debug)]
pub struct Plain;
impl fmt::Display for Plain {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { write!(f, "p") }
}
pub struct Port(pub u16);
impl FromStr for Port {
    type Err = ();
    fn from_str(_: &str) -> Result<Port, ()> { Ok(Port(1)) }
}
pub struct Host;
impl FromStr for Host {
    type Err = ();
    fn from_str(_: &str) -> Result<Host, ()> { Ok(Host) }
}
fn pay(_: Money) {}
pub fn parse(s: &str) -> Result<i32, MyErr> {
    let n = s.parse::<i32>()?; // s-try
    Ok(n)
}
pub fn by_ref(r: &Guard) {
    drop(r); // s-drop-ref
}
pub fn run(orders: Vec<Order>) {
    let _m: Money = Cents(3).into(); // s-into
    pay(Euros(4).into()); // s-into-arg
    let g = Guard(1);
    drop(g); // s-drop
    let order = Order;
    let plain = Plain;
    let _a = format!("{}", order); // s-display
    let _b = order.to_string(); // s-to-string
    let _c = format!("{:?}", plain); // s-debug-plain
    let _d = format!("{order} {p}", p = plain); // s-named
    let _p: Port = "80".parse().unwrap(); // s-parse-let
    let _q = "81".parse::<Port>().unwrap(); // s-parse-turbofish
    let _h = "x".parse::<Host>(); // s-parse-host
    orders.iter().for_each(Order::bump); // s-path
}
"#,
        )],
        checks: &[
            Has("Guard.drop", "// s-drop", "exact"),
            Not("Guard.drop", "// s-drop-ref", ""),
            Has("Order.fmt", "// s-display", "exact"),
            Has("Order.fmt", "// s-to-string", "exact"),
            Not("Plain.fmt", "// s-debug-plain", ""),
            Has("Order.fmt", "// s-named", "exact"),
            Has("Plain.fmt", "// s-named", "exact"),
            Not("Plain.fmt", "// s-display", ""),
            Has("Money.from", "// s-into", "exact"),
            Has("Money.from", "// s-into-arg", "exact"),
            Has("MyErr.from", "// s-try", "probable"),
            Not("MyErr.from", "// s-try", "exact"),
            Has("Port.from_str", "// s-parse-let", "exact"),
            Not("Host.from_str", "// s-parse-let", ""),
            Has("Port.from_str", "// s-parse-turbofish", "exact"),
            Has("Host.from_str", "// s-parse-host", "exact"),
            Has("Order.bump", "// s-path", "probable"),
            Not("Order.bump", "// s-path", "exact"),
        ],
    },
    Case {
        lang: "rust-rules-closure-bound",
        files: &[(
            "src/lib.rs",
            r#"pub struct Order;
impl Order {
    pub fn ship(&self) {}
}
pub struct Other;
impl Other {
    pub fn ship(&self) {}
}
pub struct Svc;
impl Svc {
    pub fn each<F: Fn(&Order)>(&self, f: F) {}
}
fn run(v: Svc) {
    v.each(|p| p.ship());
}
"#,
        )],
        checks: &[
            Has(
                "Order.ship",
                "p.ship()",
                "exact: Order (callback of each())",
            ),
            Not("Other.ship", "p.ship()", ""),
        ],
    },
    Case {
        lang: "rust-rules-match-binding",
        files: &[
            // An import named like the binding in another file leaves the binding local here.
            (
                "src/main.rs",
                "use ledger::{amount, Amount};\nfn main() {}\n",
            ),
            (
                "src/lib.rs",
                r#"pub mod amount {
    pub fn zero() {}
}
pub struct Amount;
impl Amount {
    pub fn cents(&self) -> i64 { 0 }
}
pub enum Txn {
    Withdraw(u32, Amount),
}
fn run(t: Txn) {
    match t {
        Txn::Withdraw(_, amount) => {
            amount.cents();
        }
    }
}
"#,
            ),
        ],
        checks: &[
            // Pattern binding resolves `Txn::Withdraw(_, amount)` to `Amount` even when another
            // file imports a module named `amount`.
            Has("Amount.cents", "amount.cents()", "exact: Amount"),
        ],
    },
    Case {
        lang: "rust-rules-self-path",
        files: &[(
            "src/lib.rs",
            r#"pub struct Repo;
impl Repo {
    fn make() -> Repo { Repo }
    fn fresh() -> Repo { Self::make() }
}
pub struct Other;
impl Other {
    fn make() -> Other { Other }
    fn fresh() -> Other { Self::make() }
}
"#,
        )],
        checks: &[
            Has("Repo.make", "Self::make()", "exact: Repo (this/self)"),
            Has("Other.make", "Self::make()", "exact: Other (this/self)"),
            Not("Repo.make", "Self::make()", "Other"),
        ],
    },
    Case {
        lang: "rust-rules-option-closure-variant-module",
        files: &[
            (
                "src/util.rs",
                "pub fn join() -> String {\n    String::new()\n}\n",
            ),
            (
                "src/lib.rs",
                r#"mod util;
pub struct Account;
impl Account {
    pub fn balance(&self) -> i64 { 0 }
}
pub struct Other;
impl Other {
    pub fn balance(&self) -> i64 { 0 }
}
#[derive(Clone, Copy)]
pub enum Priority {
    Low,
    High,
}
impl Priority {
    pub fn name(&self) -> String { String::new() }
}
fn run(a: Option<&Account>, o: Other) {
    a.map(|x| x.balance());
    o.balance();
    Priority::Low.name();
    let p = Priority::High;
    p.name();
    println!("{}", util::join());
}
"#,
            ),
        ],
        checks: &[
            Has("Account.balance", "x.balance()", "exact: Account (element)"),
            Not("Account.balance", "o.balance()", ""),
            Has("Priority.name", "Priority::Low.name()", "exact: Priority"),
            Has("Priority.name", "p.name()", "exact: Priority"),
            Has("src/util.rs join", "util::join()", "exact: util (static)"),
        ],
    },
    Case {
        lang: "rust-same-named-types",
        files: &[
            (
                "Cargo.lock",
                r##"# This file is automatically @generated by Cargo.
# It is not intended for manual editing.
version = 4

[[package]]
name = "rs2"
version = "0.1.0"
"##,
            ),
            (
                "Cargo.toml",
                r##"[package]
name = "rs2"
version = "0.1.0"
edition = "2021"
"##,
            ),
            (
                "src/billing/mod.rs",
                r##"pub struct Client;
impl Client {
    pub fn new() -> Self { Client }
    pub fn send(&self, tag: &str) { println!("billing {tag}"); }
}
"##,
            ),
            (
                "src/main.rs",
                r##"mod billing;
mod shipping;

use billing::Client;

struct App { bill: Client, ship: shipping::Client }

impl App {
    fn run(&self, c: &Client) {
        self.bill.send("p1");
        self.ship.send("q1");
        c.send("p2");
        Client::new().send("p3");
        let s = shipping::Client::new("dhl");
        s.send("q2");
        let b = Client::new();
        b.send("p4");
    }
}

fn main() {
    let a = App { bill: Client::new(), ship: shipping::Client::new("x") };
    a.run(&Client::new());
}
"##,
            ),
            (
                "src/shipping/mod.rs",
                r##"pub struct Client { pub carrier: String }
impl Client {
    pub fn new(carrier: &str) -> Self { Client { carrier: carrier.into() } }
    pub fn send(&self, tag: &str) { println!("shipping {tag} {}", self.carrier); }
}
"##,
            ),
        ],
        checks: &[
            Has("src/billing/mod.rs Client.send", "p1", "exact"),
            Not("src/shipping/mod.rs Client.send", "p1", ""),
            Has("src/billing/mod.rs Client.send", "p2", "exact"),
            Not("src/shipping/mod.rs Client.send", "p2", ""),
            Has("src/billing/mod.rs Client.send", "p3", "exact"),
            Not("src/shipping/mod.rs Client.send", "p3", ""),
            Has("src/billing/mod.rs Client.send", "p4", "exact"),
            Not("src/shipping/mod.rs Client.send", "p4", ""),
            Has("src/shipping/mod.rs Client.send", "q1", "exact"),
            Not("src/billing/mod.rs Client.send", "q1", ""),
            Has("src/shipping/mod.rs Client.send", "q2", "exact"),
            Not("src/billing/mod.rs Client.send", "q2", ""),
        ],
    },
    Case {
        lang: "php-same-named-classes",
        files: &[
            (
                "src/App/App.php",
                r##"<?php
namespace Shop\App;

use Shop\Billing\Client;
use Shop\Shipping\Client as ShipClient;
use Shop\Shipping\Shipper;

class App
{
    public function __construct(private Client $bill, private ShipClient $ship, private Shipper $shipper) {}
    public function run(Client $c): void
    {
        $this->bill->send('p1');
        $this->ship->send('q1');
        $c->send('p2');
        (new Client())->send('p3');
        $s = $this->shipper->open();
        $s->send('q2');
    }
}
"##,
            ),
            (
                "src/Billing/Client.php",
                r##"<?php
namespace Shop\Billing;
class Client { public function send(string $tag): void {} }
"##,
            ),
            (
                "src/Shipping/Client.php",
                r##"<?php
namespace Shop\Shipping;
class Client { public function send(string $tag): void {} }
class Shipper { public function open(): Client { return new Client(); } }
"##,
            ),
        ],
        checks: &[
            Has("src/Billing/Client.php Client.send", "p1", "exact"),
            Not("src/Shipping/Client.php Client.send", "p1", ""),
            Has("src/Billing/Client.php Client.send", "p2", "exact"),
            Not("src/Shipping/Client.php Client.send", "p2", ""),
            Has("src/Billing/Client.php Client.send", "p3", "exact"),
            Not("src/Shipping/Client.php Client.send", "p3", ""),
            Has("src/Shipping/Client.php Client.send", "q1", "exact"),
            Not("src/Billing/Client.php Client.send", "q1", ""),
            Has("src/Shipping/Client.php Client.send", "q2", "exact"),
            Not("src/Billing/Client.php Client.send", "q2", ""),
        ],
    },
    Case {
        lang: "vb-same-named-classes",
        files: &[
            (
                "App.vb",
                r##"Imports Billing

Public Class App
    Private ReadOnly _bill As New Client()
    Private ReadOnly _ship As New Shipping.Client()
    Private ReadOnly _shipper As New Shipping.Shipper()

    Public Sub Run(c As Client)
        _bill.Send("p1")
        _ship.Send("q1")
        c.Send("p2")
        Dim s = _shipper.Open()
        s.Send("q2")
    End Sub
End Class
"##,
            ),
            (
                "Clients.vb",
                r##"Namespace Billing
    Public Class Client
        Public Sub Send(tag As String)
        End Sub
    End Class
End Namespace

Namespace Shipping
    Public Class Client
        Public Sub Send(tag As String)
        End Sub
    End Class
    Public Class Shipper
        Public Function Open() As Client
            Return New Client()
        End Function
    End Class
End Namespace
"##,
            ),
        ],
        checks: &[
            Has("Billing.Client.Send", "p1", "exact"),
            Not("Shipping.Client.Send", "p1", ""),
            Has("Billing.Client.Send", "p2", "exact"),
            Not("Shipping.Client.Send", "p2", ""),
            Has("Shipping.Client.Send", "q1", "exact"),
            Not("Billing.Client.Send", "q1", ""),
            Has("Shipping.Client.Send", "q2", "exact"),
            Not("Billing.Client.Send", "q2", ""),
        ],
    },
    Case {
        lang: "cpp-same-named-classes",
        files: &[
            (
                "src/app.cpp",
                r##"#include "clients.h"
using billing::Client;
class App {
public:
    void run(Client& c, shipping::Client& s) {
        bill_.send("p1");
        ship_.send("q1");
        c.send("p2");
        s.send("q2");
        Client().send("p3");
        shipping::Client local;
        local.send("q3");
    }
private:
    Client bill_;
    shipping::Client ship_;
};
"##,
            ),
            (
                "src/clients.h",
                r##"#pragma once
#include <string>
namespace billing {
class Client {
public:
    void send(const std::string& tag) {}
};
}
namespace shipping {
class Client {
public:
    void send(const std::string& tag) {}
};
}
"##,
            ),
        ],
        checks: &[
            Has("billing.Client.send", "p1", "exact"),
            Not("shipping.Client.send", "p1", ""),
            Has("billing.Client.send", "p2", "exact"),
            Not("shipping.Client.send", "p2", ""),
            Has("shipping.Client.send", "q1", "exact"),
            Not("billing.Client.send", "q1", ""),
            Has("shipping.Client.send", "q2", "exact"),
            Not("billing.Client.send", "q2", ""),
            Has("shipping.Client.send", "q3", "exact"),
            Not("billing.Client.send", "q3", ""),
        ],
    },
    // C++ twins in two headers, their methods defined in sources inside the namespace; a
    // source opens one with `using namespace`.
    Case {
        lang: "cpp-namespace-twins-header-and-source",
        files: &[
            (
                "src/billing.h",
                "#pragma once\nnamespace billing {\nclass Client {\npublic:\n    void send(int n);\n};\n}\n",
            ),
            (
                "src/shipping.h",
                "#pragma once\nnamespace shipping {\nclass Client {\npublic:\n    void send(int n);\n};\n}\n",
            ),
            (
                "src/billing.cpp",
                "#include \"billing.h\"\nnamespace billing {\nvoid Client::send(int n) {}\n}\n",
            ),
            (
                "src/shipping.cpp",
                "#include \"shipping.h\"\nnamespace shipping {\nvoid Client::send(int n) {}\n}\n",
            ),
            (
                "src/app.cpp",
                "#include \"billing.h\"\n#include \"shipping.h\"\nusing namespace billing;\nvoid run(Client& c, shipping::Client& s) {\n    c.send(1);\n    s.send(2);\n}\n",
            ),
        ],
        checks: &[
            Has("billing.Client.send", "c.send(1)", "[exact"),
            Not("billing.Client.send", "s.send(2)", ""),
            Has("shipping.Client.send", "s.send(2)", "[exact"),
            Not("shipping.Client.send", "c.send(1)", ""),
        ],
    },
    // A class declared in a header, its methods defined in a source: an implicit `this` call,
    // an explicit one and a pointer's.
    Case {
        lang: "cpp-header-decl-source-def-implicit-this",
        files: &[
            (
                "src/repo.h",
                "#pragma once\nclass Repo {\npublic:\n    void save(int n);\n    void run();\n};\nclass Other {\npublic:\n    void save(int n) {}\n};\n",
            ),
            (
                "src/repo.cpp",
                "#include \"repo.h\"\nvoid Repo::save(int n) {}\nvoid Repo::run() {\n    save(1);\n    this->save(2);\n}\n",
            ),
            (
                "src/main.cpp",
                "#include \"repo.h\"\nint main() {\n    Repo* r = new Repo();\n    r->save(3);\n    Other o;\n    o.save(4);\n    return 0;\n}\n",
            ),
        ],
        checks: &[
            Has("Repo.save", "save(1)", "[exact: Repo (this/self)"),
            Has("Repo.save", "this->save(2)", "[exact"),
            Has("Repo.save", "r->save(3)", "[exact: Repo"),
            Not("Repo.save", "o.save(4)", ""),
        ],
    },
    // Overloads by argument count: the query's argument types keep the call that takes them.
    Case {
        lang: "cpp-overload-by-arg-count",
        files: &[(
            "src/main.cpp",
            "class Repo {\npublic:\n    void save(int n) {}\n    void save(int n, int m) {}\n};\nint main() {\n    Repo a;\n    a.save(1);\n    a.save(2, 3);\n    return 0;\n}\n",
        )],
        checks: &[
            Has("Repo.save(int, int)", "a.save(2, 3)", "[exact"),
            Not("Repo.save(int, int)", "a.save(1)", ""),
            Has("Repo.save(int)", "a.save(1)", "[exact"),
            Not("Repo.save(int)", "a.save(2, 3)", ""),
        ],
    },
    // A middle class's override is what its subclass calls: the base's method only through
    // the hierarchy at most.
    Case {
        lang: "cpp-middle-class-override",
        files: &[(
            "src/main.cpp",
            "class Base {\npublic:\n    virtual void save(int n) {}\n};\nclass Mid : public Base {\npublic:\n    void save(int n) override {}\n};\nclass Leaf : public Mid {};\nint main() {\n    Leaf l;\n    l.save(1);\n    Mid m;\n    m.save(2);\n    return 0;\n}\n",
        )],
        checks: &[
            Has("Mid.save", "l.save(1)", ""),
            Has("Base.save", "l.save(1)", "[hierarchy"),
            Has("Mid.save", "m.save(2)", "[exact"),
        ],
    },
    // Two calls on one line are told apart by their own arguments, not by the line.
    Case {
        lang: "cpp-overloads-on-one-line",
        files: &[(
            "src/main.cpp",
            "class Repo {\npublic:\n    int save(int n) { return n; }\n    int save(int n, int m) { return n; }\n};\nclass Other {\npublic:\n    int save(int n, int m) { return n; }\n};\nint main() {\n    Repo a;\n    Other o;\n    a.save(1); a.save(2, 3);\n    o.save(4, 5); a.save(6);\n    return 0;\n}\n",
        )],
        checks: &[
            Has("Repo.save(int)", "a.save(6)", "[exact"),
            Has("Repo.save(int, int)", "a.save(2, 3)", "[exact"),
            Not("Repo.save(int, int)", "a.save(6)", ""),
        ],
    },
    // A `.h` file is parsed as C++; its calls of a C++ method are the rules', like a `.cpp`'s.
    Case {
        lang: "cpp-method-called-in-a-h-header",
        files: &[
            (
                "src/repo.hpp",
                "class Repo {\npublic:\n    void save(int n) {}\n};\ntypedef Repo RepoT;\n",
            ),
            (
                "src/helper.h",
                "#include \"repo.hpp\"\ninline void h1() {\n    RepoT t;\n    t.save(1);\n    Repo().save(3);\n}\n",
            ),
        ],
        checks: &[
            Has("Repo.save", "t.save(1)", "[exact"),
            Has("Repo.save", "Repo().save(3)", "[exact"),
        ],
    },
    Case {
        lang: "ruby-same-named-classes",
        files: &[(
            "lib/stores.rb",
            r##"module Billing
  class Store
    def put(tag); end
  end
end

module Shipping
  class Store
    def put(tag); end
  end
end

class App
  def run
    Billing::Store.new.put('p1')
    s = Shipping::Store.new
    s.put('q1')
    b = Billing::Store.new
    b.put('p2')
  end
end
"##,
        )],
        checks: &[
            Has("Billing.Store.put", "p1", "exact"),
            Not("Shipping.Store.put", "p1", ""),
            Has("Billing.Store.put", "p2", "exact"),
            Not("Shipping.Store.put", "p2", ""),
            Has("Shipping.Store.put", "q1", "exact"),
            Not("Billing.Store.put", "q1", ""),
        ],
    },
    Case {
        lang: "scala-same-named-classes",
        files: &[
            (
                "src/main/scala/shop/app/App.scala",
                r##"package shop.app

import shop.billing.Client
import shop.shipping.Shipper

class App(bill: Client, ship: shop.shipping.Client, shipper: Shipper) {
  def run(c: Client): Unit = {
    bill.send("p1")
    ship.send("q1")
    c.send("p2")
    new Client().send("p3")
    val s = shipper.open()
    s.send("q2")
  }
}
"##,
            ),
            (
                "src/main/scala/shop/billing/Client.scala",
                r##"package shop.billing

class Client {
  def send(tag: String): Unit = println(s"billing $tag")
}
"##,
            ),
            (
                "src/main/scala/shop/shipping/Client.scala",
                r##"package shop.shipping

class Client(val carrier: String) {
  def send(tag: String): Unit = println(s"shipping $tag")
}
class Shipper {
  def open(): Client = new Client("dhl")
}
"##,
            ),
        ],
        checks: &[
            Has(
                "src/main/scala/shop/billing/Client.scala Client.send",
                "p1",
                "exact",
            ),
            Not(
                "src/main/scala/shop/shipping/Client.scala Client.send",
                "p1",
                "",
            ),
            Has(
                "src/main/scala/shop/billing/Client.scala Client.send",
                "p2",
                "exact",
            ),
            Not(
                "src/main/scala/shop/shipping/Client.scala Client.send",
                "p2",
                "",
            ),
            Has(
                "src/main/scala/shop/billing/Client.scala Client.send",
                "p3",
                "exact",
            ),
            Not(
                "src/main/scala/shop/shipping/Client.scala Client.send",
                "p3",
                "",
            ),
            Has(
                "src/main/scala/shop/shipping/Client.scala Client.send",
                "q1",
                "exact",
            ),
            Not(
                "src/main/scala/shop/billing/Client.scala Client.send",
                "q1",
                "",
            ),
            Has(
                "src/main/scala/shop/shipping/Client.scala Client.send",
                "q2",
                "exact",
            ),
            Not(
                "src/main/scala/shop/billing/Client.scala Client.send",
                "q2",
                "",
            ),
        ],
    },
    Case {
        lang: "scala-end-lines",
        files: &[(
            "Svc.scala",
            r#"class Svc {
  def getIssue(id: Int): Int =
    id + 1

  // Opens it.
  def getOpen(id: Int): Int =
    id + 2
  def text(id: Int): String = s"""${id}
    end"""
}

/** Uses it. */
class User(s: Svc) { def a(): Int = s.getIssue(1) }
"#,
        )],
        checks: &[
            Def("Svc.getIssue", "Svc.scala:2-3 "),
            Def("Svc.getOpen", "Svc.scala:6-7 "),
            Def("Svc.text", "Svc.scala:8-9 "),
            Def("Svc", "Svc.scala:1-10 "),
        ],
    },
    Case {
        lang: "scala-member-values",
        files: &[(
            "Dir.scala",
            r#"object Directory {
  val Home: String = "/home"
  lazy val DatabaseHome = Home + "/data"
  def dataFile(n: String): String = DatabaseHome + "/" + n // v-read
}
class Pool { def close(): Unit = () }
class Other { def close(): Unit = () }
class Holder {
  private val pool: Pool = new Pool
  var spare = new Other
  def go(): Unit = {
    pool.close() // v-typed
    spare.close() // v-new
  }
}
trait Audit { def log(): Unit = () }
class Mixed {
  val svc = new Pool with Audit
  def go(): Unit = svc.log() // v-mixed
}
case class Row(
  spareId: Int,
  name: String
)
class Table { val spareId = 1 }
"#,
        )],
        checks: &[
            Def("Directory.DatabaseHome", "lazy val DatabaseHome"),
            Def("Dir.scala", "`var spare = new Other`"),
            Has("Directory.DatabaseHome", "// v-read", "Directory"),
            Has("Pool.close", "// v-typed", "exact"),
            Not("Other.close", "// v-typed", ""),
            Has("Other.close", "// v-new", "exact"),
            Not("Pool.close", "// v-new", ""),
            // An object of several types is not of the first one alone.
            Has("Audit.log", "// v-mixed", ""),
            // A constructor parameter stays a definition beside a `val` of its name.
            Def("spareId", "[Row]"),
            Def("spareId", "[Table]"),
        ],
    },
    Case {
        lang: "scala-calls-without-parentheses",
        files: &[(
            "Main.scala",
            r#"class Cart(items: List[Int]) {
  def total: Int = items.sum
  def load(id: Int): Int = id
  def half: Int = total / 2 // n-bare
}
class Other { def total: Int = 0 }
class Shop(c: Cart) {
  def label(): String = s"total ${c.total}" // n-interp
  def big: Boolean = c.total > 100 // n-cond
  def infix: Int = c load 7 // n-infix
  def all(cs: List[Cart]): Int = cs.map(_.total).sum // n-lambda
  def local: Int = {
    val total = 3
    total + 1 // n-local
  }
}
"#,
        )],
        checks: &[
            Has("Cart.total", "// n-bare", "exact"),
            Has("Cart.total", "// n-interp", "exact"),
            Has("Cart.total", "// n-cond", "exact"),
            Has("Cart.load", "// n-infix", "exact"),
            Has("Cart.total", "// n-lambda", "exact"),
            Not("Cart.total", "// n-local", ""),
            Not("Other.total", "// n-cond", ""),
        ],
    },
    Case {
        lang: "scala-extensions-and-givens",
        files: &[(
            "Ext.scala",
            r#"object Opts {
  extension (opt: String) {
    def noDashes: String = opt.stripPrefix("--")
    def dashes(n: Int): String = "-" * n + opt
  }
  extension (n: Int)
    def squared(): Int = n * n
    def cubed(): Int = n * n * n
  given byLength: Ordering[Array[Int]] = Ordering.by(_.length)
}
class Use {
  import Opts.*
  def a(s: String): String = s.dashes(2) // e-second
  def b(s: String): String = s.noDashes // e-bare
  def c(n: Int): Int = n.cubed() // e-indented
}
"#,
        )],
        checks: &[
            Def("noDashes", "def noDashes"),
            Def("dashes", "def dashes"),
            Def("squared", "def squared"),
            Def("cubed", "def cubed"),
            Def("byLength", "given byLength"),
            Has("dashes", "// e-second", ""),
            Has("noDashes", "// e-bare", ""),
            Has("cubed", "// e-indented", ""),
        ],
    },
    Case {
        lang: "scala-placeholder-receiver",
        files: &[(
            "Hook.scala",
            r#"trait IssueHook { def created(id: Int): Unit = () }
class Reg(hooks: List[IssueHook]) {
  def one(): Unit = hooks.foreach(_.created(1)) // h-placeholder
  def two(): Unit = hooks.foreach(h => h.created(2)) // h-named
}
"#,
        )],
        checks: &[
            Has("IssueHook.created", "// h-placeholder", ""),
            Has("IssueHook.created", "// h-named", ""),
            Has("IssueHook.created", "// h-placeholder", "exact"),
        ],
    },
    Case {
        lang: "scala-patterns",
        files: &[(
            "Ev.scala",
            r#"sealed trait Event
case class Placed(id: Int, total: Int) extends Event { def ship(): Unit = () }
case class Lost(id: Int) extends Event { def ship(): Unit = () }
case object Closed extends Event
object Even { def unapply(n: Int): Option[Int] = if (n % 2 == 0) Some(n / 2) else None }
class Handler {
  def a(e: Event): Int = e match {
    case Placed(id, _) => id // m-extract
    case Closed => 0 // m-object
    case _ => 1
  }
  def b(e: Event): Unit = e match {
    case p: Placed => // m-typed
      p.ship() // m-call
    case _ =>
  }
  def c(n: Int): Int = n match {
    case Even(h) => h // m-unapply
    case _ => n
  }
}
"#,
        )],
        checks: &[
            Has("Placed", "// m-extract", ""),
            Has("Placed", "// m-typed", ""),
            Has("Closed", "// m-object", ""),
            Has("Even", "// m-unapply", ""),
            Has("Placed.ship", "// m-call", "exact"),
            Not("Lost.ship", "// m-call", ""),
        ],
    },
    Case {
        lang: "scala-members-of-option-and-local-defs",
        files: &[
            (
                "Opt.scala",
                r#"class Money { def get: Int = 1
  def isDefined = true
  def cents = 1 }
class Shop {
  def size: Int = 0
  def a(o: Option[Money]) = o.isDefined // o-defined
  def b(o: Option[Money]) = o.get // o-get
  def c(m: Money) = m.get // o-own
  def d = { def size = 7
    size } // o-local
  def e = new Runnable { def size = 3
    def z = size } // o-anonymous
  def f = size // o-member
}
"#,
            ),
            (
                "Slick.scala",
                r#"trait OrderComponent {
  lazy val Orders = TableQuery[Orders]
  class Orders(tag: Tag) extends Table(tag)
}
"#,
            ),
            (
                "Service.scala",
                "trait Service {\n  def all = Orders.filter(_.open) // o-slick\n}\n",
            ),
            (
                "Url.scala",
                "class A { val url = \"a\" }\nclass B { val url = \"b\" }\nclass U {\n  def f = m { form => g(form.url) }\n}\n",
            ),
        ],
        checks: &[
            Not("Money.isDefined", "// o-defined", ""),
            Not("Money.get", "// o-get", ""),
            Has("Money.get", "// o-own", "exact"),
            Not("Shop.size", "// o-local", ""),
            Not("Shop.size", "// o-anonymous", ""),
            Has("Shop.size", "// o-member", "exact"),
            Has("OrderComponent.Orders", "// o-slick", "exact"),
            Def("OrderComponent.Orders", "lazy val Orders"),
            Out("A.url", "Url.scala:4"),
            NoOut("A.url", "x2"),
        ],
    },
    Case {
        lang: "kotlin-same-named-classes",
        files: &[
            (
                "src/main/kotlin/shop/app/App.kt",
                r##"package shop.app

import shop.billing.Client
import shop.shipping.Shipper
import shop.shipping.Client as ShipClient

class App(private val bill: Client, private val ship: ShipClient, private val shipper: Shipper) {
    fun run(c: Client) {
        bill.send("p1")
        ship.send("q1")
        c.send("p2")
        Client().send("p3")
        val s = shipper.open()
        s.send("q2")
        shipper.open().send("q3")
        val explicit: shop.shipping.Client = ShipClient("x")
        explicit.send("q4")
    }
}
"##,
            ),
            (
                "src/main/kotlin/shop/billing/Client.kt",
                r##"package shop.billing

class Client {
    fun send(tag: String) = println("billing $tag")
}
"##,
            ),
            (
                "src/main/kotlin/shop/shipping/Client.kt",
                r##"package shop.shipping

class Client(val carrier: String) {
    fun send(tag: String) = println("shipping $tag")
}

class Shipper {
    fun open(): Client = Client("dhl")
}
"##,
            ),
        ],
        checks: &[
            Has(
                "src/main/kotlin/shop/billing/Client.kt Client.send",
                "p1",
                "exact",
            ),
            Not(
                "src/main/kotlin/shop/shipping/Client.kt Client.send",
                "p1",
                "",
            ),
            Has(
                "src/main/kotlin/shop/billing/Client.kt Client.send",
                "p2",
                "exact",
            ),
            Not(
                "src/main/kotlin/shop/shipping/Client.kt Client.send",
                "p2",
                "",
            ),
            Has(
                "src/main/kotlin/shop/billing/Client.kt Client.send",
                "p3",
                "exact",
            ),
            Not(
                "src/main/kotlin/shop/shipping/Client.kt Client.send",
                "p3",
                "",
            ),
            Has(
                "src/main/kotlin/shop/shipping/Client.kt Client.send",
                "q1",
                "exact",
            ),
            Not(
                "src/main/kotlin/shop/billing/Client.kt Client.send",
                "q1",
                "",
            ),
            Has(
                "src/main/kotlin/shop/shipping/Client.kt Client.send",
                "q2",
                "exact",
            ),
            Not(
                "src/main/kotlin/shop/billing/Client.kt Client.send",
                "q2",
                "",
            ),
            Has(
                "src/main/kotlin/shop/shipping/Client.kt Client.send",
                "q3",
                "exact",
            ),
            Not(
                "src/main/kotlin/shop/billing/Client.kt Client.send",
                "q3",
                "",
            ),
            Has(
                "src/main/kotlin/shop/shipping/Client.kt Client.send",
                "q4",
                "exact",
            ),
            Not(
                "src/main/kotlin/shop/billing/Client.kt Client.send",
                "q4",
                "",
            ),
        ],
    },
    Case {
        // The subclass assigns the field its base declares (`this.router = options.router`):
        // the base's declared type answers, the twin `Hono` in `preset.ts` does not.
        lang: "ts-same-named-subclass-assigns-base-field",
        files: &[
            (
                "router.ts",
                r##"export interface Router<T> {
  match(method: string, path: string): T
}
"##,
            ),
            (
                "trie.ts",
                r##"import type { Router } from './router'
export class TrieRouter<T> implements Router<T> {
  match(method: string, path: string): T { return null as T }
}
"##,
            ),
            (
                "hono-base.ts",
                r##"import type { Router } from './router'
export type HonoOptions<E> = { router?: Router<E> } & ({ a?: E } | { b?: E })
class Hono<E> {
  router!: Router<E>
}
export { Hono as HonoBase }
"##,
            ),
            (
                "hono.ts",
                r##"import { HonoBase } from './hono-base'
import type { HonoOptions } from './hono-base'
import { TrieRouter } from './trie'
export class Hono<E> extends HonoBase<E> {
  constructor(options: HonoOptions<E> = {}) {
    super()
    this.router = options.router
  }
}
"##,
            ),
            (
                "preset.ts",
                r##"import { HonoBase } from './hono-base'
export class Hono extends HonoBase {}
"##,
            ),
            (
                "dev.ts",
                r##"import type { Hono } from './hono'
export const routerName = (app: Hono<string>) => {
  app.router.match('GET', '/') // c1
}
"##,
            ),
        ],
        checks: &[Has("Router.match", "c1", "exact")],
    },
    Case {
        // A tsconfig `paths` import (`@ghost/api/...`) the resolver cannot follow still names
        // its twin by the path segments it shares with one file.
        lang: "ts-same-named-alias-path-import",
        files: &[
            (
                "apps/api/src/services/user/user.service.ts",
                r##"export class UserService {
  public count(n?: number) { return 1 }
}
"##,
            ),
            (
                "apps/client/src/app/services/user/user.service.ts",
                r##"export class UserService {
  public count(n?: number) { return 2 }
}
"##,
            ),
            (
                "apps/api/src/app/info/info.service.ts",
                r##"import { UserService } from '@ghost/api/services/user/user.service';
export class InfoService {
  public constructor(private readonly userService: UserService) {}
  public a() { return this.userService.count(1) } // c1
  public b(u: UserService) { return u.count(2) } // c2
}
"##,
            ),
        ],
        checks: &[
            Has(
                "apps/api/src/services/user/user.service.ts UserService.count",
                "c1",
                "exact",
            ),
            Has(
                "apps/api/src/services/user/user.service.ts UserService.count",
                "c2",
                "exact",
            ),
            Not(
                "apps/client/src/app/services/user/user.service.ts UserService.count",
                "c1",
                "",
            ),
            Not(
                "apps/client/src/app/services/user/user.service.ts UserService.count",
                "c2",
                "",
            ),
        ],
    },
    Case {
        lang: "ts-fluent-this-return",
        files: &[
            (
                "v.ts",
                r##"export class Validator<T> {
  rule(f: (v: T) => boolean): this { return this; }
  check(v: T): T { return v; }
}
export const userV = new Validator<string>()
  .rule(s => !!s)
  .rule(s => s.length > 0); // r2
"##,
            ),
            (
                "app.ts",
                r##"import { userV, Validator } from './v';
const local = new Validator<number>().rule(n => n > 0);
export function go() {
  userV.check('x'); // c1
  local.check(1); // c2
}
"##,
            ),
        ],
        checks: &[
            Has("Validator.check", "c1", "exact"),
            Has("Validator.check", "c2", "exact"),
            Has(
                "Validator.rule",
                "",
                "exact: Validator (inferred via rule())",
            ),
        ],
    },
    Case {
        lang: "ts-react-context-default-value",
        files: &[
            (
                "store.ts",
                r##"import { createContext } from 'react';
export class TodoStore {
  snapshot(): number[] { return []; }
}
export const StoreContext = createContext(new TodoStore());
"##,
            ),
            (
                "hooks.ts",
                r##"import { useContext } from 'react';
import { StoreContext } from './store';
export function useStore() {
  const store = useContext(StoreContext);
  return store.snapshot();
}
"##,
            ),
        ],
        checks: &[Has("TodoStore.snapshot", "store.snapshot()", "exact")],
    },
    Case {
        lang: "csharp-property-pattern-designation",
        files: &[(
            "Shop.cs",
            r##"namespace Shop
{
    public enum OrderStatus { Paid, Open }
    public class Order
    {
        public OrderStatus Status { get; set; }
        public decimal Tax(decimal r) => r;
    }
    public class Svc
    {
        public string Describe(object x) => x switch
        {
            Order { Status: OrderStatus.Paid } o => $"paid {o.Tax(0.1m)}",
            _ => "?",
        };
    }
}
"##,
        )],
        checks: &[Has("Order.Tax", "o.Tax(0.1m)", "exact")],
    },
    Case {
        lang: "ts-lone-callee-arity-misfit",
        files: &[(
            "app.ts",
            r##"function fmt(a: string, b: string): string { return a + b; }
export function run(): string {
  return fmt('x');
}
"##,
        )],
        checks: &[Out("run", "fmt():1 [candidate]")],
    },
    Case {
        lang: "java-overload-collection-param",
        files: &[
            (
                "src/u/Strings.java",
                r##"package u;
import java.util.*;
public final class Strings {
  public static String join(Collection<String> parts) { return String.join(",", parts); }
  public static String join(String sep, String... parts) { return String.join(sep, parts); }
}
"##,
            ),
            (
                "src/a/Report.java",
                r##"package a;
import java.util.*;
import u.Strings;
public class Report {
  String tags(Set<String> all) {
    return Strings.join(all);
  }
}
"##,
            ),
        ],
        checks: &[
            Def("Strings.join(Collection)", "Strings.java:4"),
            Has("Strings.join(Collection)", "Strings.join(all)", ""),
            Not("Strings.join(String, String...)", "Strings.join(all)", ""),
        ],
    },
    Case {
        lang: "java-overload-jdk-supers",
        files: &[(
            "Ov.java",
            r##"package p;

import java.math.BigDecimal;
import java.util.ArrayList;
import java.util.List;
import java.util.stream.Stream;

class Ov {
    void m(CharSequence s) {}
    void m(Object o) {}
    void n(Number x) {}
    void n(Object o) {}
    void l(List<String> xs) {}
    void l(Object o) {}
    void k(String s) {}
    void k(Foo f) {}
    void st(List<String> xs) {}
    void st(Stream<String> xs) {}
    void cmp(Comparable<String> c) {}
    void cmp(Foo f) {}

    void use(String s, Integer i, ArrayList<String> al, BigDecimal bd, List<String> li) {
        m(s); // m-var
        m("lit"); // m-lit
        n(i); // n-boxed
        n(3); // n-int
        n(bd); // n-big
        l(al); // l-arraylist
        k(s); // k-string
        st(li); // st-list
        cmp(s); // cmp-string
    }
}
class Foo {}
"##,
        )],
        checks: &[
            Has("Ov.m(CharSequence)", "// m-var", "exact"),
            Has("Ov.m(CharSequence)", "// m-lit", "exact"),
            Not("Ov.m(Object)", "// m-var", ""),
            Not("Ov.m(Object)", "// m-lit", ""),
            Has("Ov.n(Number)", "// n-boxed", "exact"),
            Not("Ov.n(Object)", "// n-boxed", ""),
            Has("Ov.n(Number)", "// n-big", "exact"),
            Not("Ov.n(Object)", "// n-big", ""),
            Has("Ov.cmp(Comparable)", "// cmp-string", "exact"),
            Has("Ov.l(List)", "// l-arraylist", "probable"),
            Has("Ov.l(Object)", "// l-arraylist", "probable"),
            Not("Ov.l(Object)", "// l-arraylist", "exact"),
            Has("Ov.n(Number)", "// n-int", "exact"),
            Has("Ov.k(String)", "// k-string", "exact"),
            Not("Ov.k(Foo)", "// k-string", ""),
            Has("Ov.st(List)", "// st-list", "exact"),
            Not("Ov.st(Stream)", "// st-list", ""),
            Not("Ov.cmp(Foo)", "// cmp-string", ""),
        ],
    },
    Case {
        lang: "java-overload-inherited-rival",
        files: &[(
            "A.java",
            r##"package p;

class Base {
    void m(String s) {}
    void k(Object o) {}
}
class Sub extends Base {
    void m(Object o) {}
    void m(Integer i) {}
    @Override void k(Object o) {}
    void k(Integer i) {}
    void use(Sub b) {
        b.m("x"); // inh-string
        b.m(1); // own-int
        b.k("x"); // ovr-object
    }
}
"##,
        )],
        checks: &[
            Not("Sub.m(Object)", "// inh-string", ""),
            Has("Base.m(String)", "// inh-string", ""),
            Has("Sub.m(Integer)", "// own-int", "exact"),
            Has("Sub.k(Object)", "// ovr-object", "exact"),
            Not("Sub.k(Integer)", "// ovr-object", ""),
        ],
    },
    Case {
        lang: "java-overload-nested-twins",
        files: &[
            (
                "A.java",
                r##"package p;

class A {
    static class Builder {
        Builder name(Object o) { return this; }
    }
    void use(A.Builder b) {
        b.name("x"); // a-call
    }
}
"##,
            ),
            (
                "B.java",
                r##"package p;

class B {
    static class Builder {
        Builder name(String s) { return this; }
    }
}
"##,
            ),
            (
                "S.java",
                r##"package q;

class C {
    static class Maker {
        Maker name(Object o) { return this; }
    }
    void use(C.Maker b) {
        b.name("x"); // c-call
    }
}
class D {
    static class Maker {
        Maker name(String s) { return this; }
    }
}
"##,
            ),
        ],
        checks: &[
            Has("Builder.name(Object)", "// a-call", "exact"),
            Not("Builder.name(String)", "// a-call", ""),
            Has("Maker.name(Object)", "// c-call", "exact"),
            Not("Maker.name(String)", "// c-call", ""),
        ],
    },
    Case {
        lang: "csharp-overload-nested-twins",
        files: &[(
            "S.cs",
            r##"namespace P {
class A {
    public class Builder { public Builder Name(object o) { return this; } }
    void Use(A.Builder b) {
        b.Name("x"); // a-call
    }
}
class B {
    public class Builder { public Builder Name(string s) { return this; } }
}
}
"##,
        )],
        checks: &[
            Has("Builder.Name(object)", "// a-call", "exact"),
            Not("Builder.Name(string)", "// a-call", ""),
        ],
    },
    Case {
        lang: "java-overload-object-arg",
        files: &[(
            "Ov.java",
            r##"package p;

import java.util.ArrayList;
import java.util.List;

class Ov {
    void l(List<String> xs) {}
    void l(Object o) {}
    void n(Number x) {}
    void n(Object o) {}
    void use(Object o, ArrayList<String> al) {
        l(o); // l-object
        n(o); // n-object
        l(al); // l-arraylist
    }
}
"##,
        )],
        checks: &[
            Not("Ov.l(List)", "// l-object", ""),
            Has("Ov.l(Object)", "// l-object", "exact"),
            Not("Ov.n(Number)", "// n-object", ""),
            Has("Ov.n(Object)", "// n-object", "exact"),
            Has("Ov.l(List)", "// l-arraylist", "probable"),
            Has("Ov.l(Object)", "// l-arraylist", "probable"),
        ],
    },
    Case {
        lang: "csharp-overload-partial-parts",
        files: &[
            (
                "P1.cs",
                r##"namespace N {
public partial class Svc {
    public void M(object o) {}
    public void M(int i) {}
    public void Use() {
        M("x"); // part-string
        M(1); // part-int
    }
}
}
namespace A {
public class Twn {
    public void M(object o) {}
    public void Use() { M("x"); } // twin-own
}
}
"##,
            ),
            (
                "P2.cs",
                r##"namespace N {
public partial class Svc {
    public void M(string s) {}
}
}
namespace B {
public class Twn {
    public void M(string s) {}
}
}
"##,
            ),
        ],
        checks: &[
            Not("Svc.M(object)", "// part-string", ""),
            Has("Svc.M(string)", "// part-string", "exact"),
            Has("Svc.M(int)", "// part-int", "exact"),
            Has("Twn.M(object)", "// twin-own", "exact"),
            Not("Twn.M(string)", "// twin-own", ""),
        ],
    },
    // A path into another workspace crate names that crate's root, not every `lib.rs` loaded.
    Case {
        lang: "rust-rules-other-crate-root",
        files: &[
            ("Cargo.toml", "[workspace]\nmembers = [\"crates/*\"]\n"),
            ("crates/alpha/Cargo.toml", "[package]\nname = \"alpha\"\n"),
            ("crates/beta/Cargo.toml", "[package]\nname = \"beta\"\n"),
            ("crates/app/Cargo.toml", "[package]\nname = \"app\"\n"),
            (
                "crates/alpha/src/lib.rs",
                "pub struct Conn;\nimpl Conn {\n    pub fn open(&self) {}\n}\n",
            ),
            (
                "crates/beta/src/lib.rs",
                "pub struct Conn;\nimpl Conn {\n    pub fn open(&self) {}\n}\n",
            ),
            (
                "crates/app/src/main.rs",
                "use alpha::Conn;\nuse beta::Conn as BConn;\nfn a(x: Conn) {\n    x.open();\n}\nfn b(y: BConn) {\n    y.open();\n}\n",
            ),
        ],
        checks: &[
            Has(
                "alpha::Conn.open",
                "x.open()",
                "exact: crates.alpha.src.lib.Conn",
            ),
            Not("alpha::Conn.open", "y.open()", ""),
            Has(
                "beta::Conn.open",
                "y.open()",
                "exact: crates.beta.src.lib.Conn",
            ),
        ],
    },
    // A crate root the loader did not reach (it only re-exports) leaves the name undecided.
    Case {
        lang: "rust-rules-other-crate-root-unloaded",
        files: &[
            ("Cargo.toml", "[workspace]\nmembers = [\"crates/*\"]\n"),
            ("crates/alpha/Cargo.toml", "[package]\nname = \"alpha\"\n"),
            ("crates/beta/Cargo.toml", "[package]\nname = \"beta\"\n"),
            ("crates/app/Cargo.toml", "[package]\nname = \"app\"\n"),
            (
                "crates/alpha/src/lib.rs",
                "pub struct Conn;\nimpl Conn {\n    pub fn open(&self) {}\n}\n",
            ),
            ("crates/beta/src/lib.rs", "mod inner;\npub use inner::*;\n"),
            (
                "crates/beta/src/inner.rs",
                "pub struct Conn;\nimpl Conn {\n    pub fn open(&self) {}\n}\n",
            ),
            (
                "crates/app/src/main.rs",
                "use alpha::Conn;\nuse beta::Conn as BConn;\nfn a(x: Conn) {\n    x.open();\n}\nfn b(y: BConn) {\n    y.open();\n}\n",
            ),
        ],
        checks: &[
            Has(
                "alpha::Conn.open",
                "x.open()",
                "exact: crates.alpha.src.lib.Conn",
            ),
            Not("alpha::Conn.open", "y.open()", "exact"),
            Has("crates/beta/src/inner.rs Conn.open", "y.open()", "probable"),
        ],
    },
    // A relative path in `net/mod.rs` names its own child module first; `super::` in an inline
    // module names the file's module.
    Case {
        lang: "rust-rules-relative-path-own-module",
        files: &[
            (
                "src/main.rs",
                "mod conn;\nmod net;\nuse conn::Conn;\nfn top(t: Conn) {\n    t.open();\n}\nfn main() {}\n",
            ),
            (
                "src/conn.rs",
                "pub struct Conn;\nimpl Conn {\n    pub fn open(&self) {}\n}\n",
            ),
            (
                "src/net/conn.rs",
                "pub struct Conn;\nimpl Conn {\n    pub fn open(&self) {}\n}\n",
            ),
            (
                "src/net/mod.rs",
                "mod conn;\nuse conn::Conn;\nfn n(c: Conn) {\n    c.open();\n}\nmod deep {\n    use super::Conn;\n    fn d(k: Conn) {\n        k.open();\n    }\n}\n",
            ),
        ],
        checks: &[
            Has(
                "src/net/conn.rs Conn.open",
                "c.open()",
                "exact: src.net.conn.Conn",
            ),
            Has(
                "src/net/conn.rs Conn.open",
                "k.open()",
                "exact: src.net.conn.Conn",
            ),
            Not("src/conn.rs Conn.open", "c.open()", ""),
            Not("src/conn.rs Conn.open", "k.open()", ""),
            Has("src/conn.rs Conn.open", "t.open()", "exact: src.conn.Conn"),
        ],
    },
    // Go decided by the rules alone: packages, embedding, method sets, package values.
    Case {
        lang: "go-rules-packages-and-embedding",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "billing/c.go",
                "package billing\n\ntype Client struct{}\n\nfunc (c *Client) Send() {}\n\ntype Base struct{}\n\nfunc (b *Base) Close() {}\n\ntype Service struct{ *Base }\n",
            ),
            (
                "shipping/c.go",
                "package shipping\n\ntype Client struct{}\n\nfunc (c Client) Send() {}\n",
            ),
            (
                "app/app.go",
                r#"package app

import (
	bill "example.com/m/billing"
	"example.com/m/shipping"
)

func run(x *bill.Client, y shipping.Client, s bill.Service) {
	x.Send()
	y.Send()
	s.Close()
}
"#,
            ),
        ],
        checks: &[
            Has(
                "billing/c.go Client.Send",
                "x.Send()",
                "exact: billing.Client",
            ),
            Not("billing/c.go Client.Send", "y.Send()", ""),
            Has(
                "shipping/c.go Client.Send",
                "y.Send()",
                "exact: shipping.Client",
            ),
            Not("shipping/c.go Client.Send", "x.Send()", ""),
            Has("Base.Close", "s.Close()", "exact: Service"),
        ],
    },
    Case {
        lang: "go-rules-method-sets-and-values",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "model/m.go",
                r#"package model

import "io"

type Category int

const (
	Tools Category = iota
	Food
)

func (c Category) Label() string { return "" }

func Parse(s string) (Category, error) { return Tools, nil }

type Saver interface{ Save() }

type Repo struct{}

func (r *Repo) Save() {}

type Reader interface{ Read() string }

type Buf struct{ io.Reader }

type Box[T any] struct{ v T }

func (b *Box[T]) Get() T { return b.v }

func NewBox[T any](v T) *Box[T] { return &Box[T]{v: v} }

type Inner struct{ box *Box[int] }

type Outer struct{ in Inner }
"#,
            ),
            (
                "app/app.go",
                r#"package app

import "example.com/m/model"

func run(s model.Saver, b model.Buf, o model.Outer, p []byte) {
	model.Tools.Label()
	c, err := model.Parse("x")
	_ = err
	c.Label()
	s.Save()
	b.Read(p)
	o.in.box.Get()
	nb := model.NewBox("s")
	nb.Get()
}
"#,
            ),
        ],
        checks: &[
            Has("Category.Label", "model.Tools.Label()", "exact: Category"),
            Has(
                "Category.Label",
                "c.Label()",
                "exact: Category (inferred via Parse())",
            ),
            Has("Repo.Save", "s.Save()", "hierarchy: Saver"),
            // `io.Reader` is not the repository's `Reader`: its `Read` takes an argument.
            Has("Reader.Read", "b.Read(p)", "probable:"),
            Not("Reader.Read", "b.Read(p)", "exact"),
            Has("Box.Get", "o.in.box.Get()", "exact: Box (field .box)"),
            Has("Box.Get", "nb.Get()", "exact: Box (inferred via NewBox())"),
        ],
    },
    // A1: an import is written by its package clause's name (`ship-svc/` declares
    // `shipping`); a major-version path (`go-redis/v9`) by the name before it.
    Case {
        lang: "go-rules-package-name-not-last-segment",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "billing/c.go",
                "package billing\n\ntype Client struct{}\n\nfunc (c *Client) Send() {}\n\nfunc (c *Client) Get(k string) {}\n",
            ),
            (
                "ship-svc/c.go",
                "package shipping\n\ntype Client struct{}\n\nfunc (c *Client) Send() {}\n",
            ),
            (
                "main.go",
                r#"package main

import (
	"example.com/m/billing"
	"example.com/m/ship-svc"
	"github.com/redis/go-redis/v9"
)

func main() {
	b := &billing.Client{}
	b.Send()
	s := &shipping.Client{}
	s.Send()
	var rdb *redis.Client = redis.NewClient()
	rdb.Get("k")
}
"#,
            ),
        ],
        checks: &[
            Has("billing/c.go Client.Send", "b.Send()", "exact"),
            Not("billing/c.go Client.Send", "s.Send()", "exact"),
            Has("ship-svc/c.go Client.Send", "s.Send()", "exact"),
            Not("ship-svc/c.go Client.Send", "b.Send()", ""),
            Not("Client.Get", "rdb.Get(", "exact"),
        ],
    },
    // A2: a range variable and a named result hide a package-level variable of their name.
    Case {
        lang: "go-rules-locals-hide-package-vars",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                r#"package main

type A struct{}

func (a *A) Do() {}

type B struct{}

func (b *B) Do() {}

var conn = &A{}

func loop(ch chan *B) {
	for conn := range ch {
		conn.Do() // range
	}
}

func open() (conn *B) {
	conn = &B{}
	conn.Do() // result
	return
}

func keep() { conn.Do() }
"#,
            ),
        ],
        checks: &[
            Not("A.Do", "// range", "exact"),
            Not("A.Do", "// result", "exact"),
            Has("B.Do", "// result", "exact: B"),
            Has("A.Do", "func keep()", "exact: A"),
        ],
    },
    // A3, B4: Go runs the `m` at the shallowest embedding depth; two there are ambiguous; an
    // embedded interface the owner satisfies is reached through the hierarchy.
    Case {
        lang: "go-rules-embedding-depth",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                r#"package main

type Base struct{}

func (b *Base) Save() {}

type Mid struct{ *Base }

type Other struct{}

func (o *Other) Save() {}

type Right struct{ *Other }

type Top struct {
	Mid
	*Other
}

type Both struct {
	Mid
	Right
}

type Saver interface{ Save() }

type Deco struct{ Saver }

type Repo struct{}

func (r *Repo) Load() {}

func (r *Repo) Save() {}

func main() {
	t := Top{}
	t.Save() // top
	var b Both
	b.Save() // both
	d := Deco{&Repo{}}
	d.Save() // deco
}
"#,
            ),
        ],
        checks: &[
            Not("Base.Save", "// top", ""),
            Has("Other.Save", "// top", "exact: Top"),
            Has("Base.Save", "// both", "probable"),
            Not("Base.Save", "// both", "exact"),
            Has("Repo.Save", "// deco", "hierarchy"),
        ],
    },
    // B2: a type shadowing the owner's promoted method runs its own: `l.Close()` is no call of
    // `File.Close`, though the query lists `Logged.Close` (`go run` prints `Logged.Close`).
    Case {
        lang: "go-rules-listed-shadowing-def",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                r#"package main

type File struct{}

func (f *File) Close() {}

type Logged struct{ *File }

func (l Logged) Close() {}

func use(l Logged, f *File) {
	l.Close()
	f.Close()
}
"#,
            ),
        ],
        checks: &[
            Def("File.Close", "Logged"),
            Not("File.Close", "l.Close()", ""),
            Has("Logged.Close", "l.Close()", "exact: Logged"),
            Has("File.Close", "f.Close()", "exact: File"),
        ],
    },
    // Go spec coverage: a bare call of a local or of another package's unexported function.
    Case {
        lang: "go-spec-scope",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                "package main\n\nimport \"example.com/m/one\"\n\nfunc helper() {}\n\n\
                 func shadow() {\n\thelper := func() {}\n\thelper() // local\n}\n\n\
                 func use() {\n\thelper() // pkg\n\t_ = min(3, 4)\n\tone.Small()\n}\n",
            ),
            (
                "one/one.go",
                "package one\n\nfunc min(a, b int) int { return a }\n\n\
                 func Small() int { return min(1, 2) }\n",
            ),
        ],
        checks: &[
            Has("helper", "helper() // pkg", "exact"),
            Not("helper", "helper() // local", ""),
            Has("min", "min(1, 2)", "exact"),
            Not("min", "min(3, 4)", ""),
        ],
    },
    Case {
        lang: "go-spec-function",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                "package main\n\nfunc Fn() {}\n\nfunc funcs(Fn func()) {\n\tFn() // param\n}\n\n\
                 func main() {\n\tFn() // pkg\n}\n",
            ),
        ],
        checks: &[
            Has("Fn", "Fn() // pkg", "exact"),
            Not("Fn", "Fn() // param", ""),
        ],
    },
    Case {
        lang: "go-spec-short-var",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                "package main\n\ntype I interface{ M() }\n\ntype T struct{}\n\nfunc (T) M() {}\n\n\
                 type F struct{}\n\nfunc (F) M() {}\n\nfunc shorts() {\n\tvar i I = F{}\n\
                 \ti, n := T{}, 1\n\ti.M() // redeclared\n\t_ = n\n}\n",
            ),
        ],
        checks: &[
            Has("I.M", "i.M() // redeclared", "exact"),
            Has("T.M", "i.M() // redeclared", "hierarchy"),
        ],
    },
    Case {
        lang: "go-spec-selectors",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                "package main\n\ntype T struct{}\n\nfunc (T) M() {}\n\ntype Outer struct{ T }\n\n\
                 func (Outer) M() {}\n\nfunc sel(o Outer) {\n\to.M() // outer\n\
                 \to.T.M() // inner\n}\n",
            ),
        ],
        checks: &[
            Has("Outer.M", "o.M() // outer", "exact"),
            Not("T.M", "o.M() // outer", ""),
            Has("T.M", "o.T.M() // inner", "exact"),
        ],
    },
    Case {
        lang: "go-spec-build",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            ("main.go", "package main\n\nfunc main() {\n\tPlat()\n}\n"),
            ("plat_linux.go", "package main\n\nfunc Plat() {}\n"),
            (
                "plat_ignore.go",
                "//go:build ignore\n\npackage main\n\nfunc Plat() {}\n",
            ),
        ],
        checks: &[
            Has("plat_linux.go Plat", "Plat()", "exact"),
            Not("plat_ignore.go Plat", "Plat()", ""),
        ],
    },
    Case {
        lang: "go-spec-type-switch",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                "package main\n\ntype I interface{ M() }\n\ntype J interface{ N() }\n\n\
                 type T struct{}\n\nfunc (T) M() {}\n\nfunc (T) N() {}\n\ntype U struct{}\n\n\
                 func (U) M() {}\n\nfunc sw(i I, a any) {\n\tswitch v := i.(type) {\n\tcase T:\n\
                 \t\tv.M() // one\n\tcase U, nil:\n\t\tv.M() // many\n\tdefault:\n\
                 \t\tv.M() // dflt\n\t}\n\tswitch w := a.(type) {\n\tcase J:\n\
                 \t\tw.N() // iface\n\t}\n}\n",
            ),
        ],
        checks: &[
            Has("T.M", "v.M() // one", "exact"),
            Not("U.M", "v.M() // one", ""),
            Has("I.M", "v.M() // many", "exact"),
            Has("U.M", "v.M() // many", "hierarchy"),
            Has("I.M", "v.M() // dflt", "exact"),
            Has("J.N", "w.N() // iface", "exact"),
            Has("T.N", "w.N() // iface", "hierarchy"),
        ],
    },
    Case {
        lang: "go-spec-type-assert",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                "package main\n\ntype I interface{ M() }\n\ntype J interface{ N() }\n\n\
                 type T struct{}\n\nfunc (T) M() {}\n\nfunc (T) N() {}\n\ntype U struct{}\n\n\
                 func (U) M() {}\n\nfunc as(i I, a any) {\n\ti.(T).M()\n\ta.(J).N()\n}\n",
            ),
        ],
        checks: &[
            Has("T.M", "i.(T).M()", "exact"),
            Not("I.M", "i.(T).M()", ""),
            Not("U.M", "i.(T).M()", ""),
            Has("J.N", "a.(J).N()", "exact"),
            Has("T.N", "a.(J).N()", "hierarchy"),
        ],
    },
    Case {
        lang: "go-spec-select",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                "package main\n\ntype T struct{}\n\nfunc (T) M() {}\n\ntype U struct{}\n\n\
                 func (U) M() {}\n\nfunc sel() {\n\tch := make(chan U, 1)\n\tselect {\n\
                 \tcase v := <-ch:\n\t\tv.M() // recv\n\t}\n}\n",
            ),
        ],
        checks: &[
            Has("U.M", "v.M() // recv", "exact"),
            Not("T.M", "v.M() // recv", ""),
        ],
    },
    Case {
        lang: "go-spec-var",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                "package main\n\ntype T struct{}\n\nfunc (T) M() {}\n\ntype F struct{}\n\n\
                 func (F) M() {}\n\nfunc vars() {\n\tvar a, b = T{}, F{}\n\tb.M() // second\n\
                 \tvar u, v T\n\tv.M() // shared\n\t_, _ = a, u\n}\n",
            ),
        ],
        checks: &[
            Has("F.M", "b.M() // second", "exact"),
            Not("T.M", "b.M() // second", ""),
            Has("T.M", "v.M() // shared", "exact"),
            Not("F.M", "v.M() // shared", ""),
        ],
    },
    Case {
        lang: "go-spec-for-range",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.23\n"),
            (
                "main.go",
                "package main\n\ntype T struct{}\n\nfunc (T) M() {}\n\ntype U struct{}\n\n\
                 func (U) M() {}\n\nfunc raw(yield func(U) bool) { yield(U{}) }\n\n\
                 func loops() {\n\tfor u := range raw {\n\t\tu.M() // ranged\n\t}\n}\n",
            ),
        ],
        checks: &[
            Has("U.M", "u.M() // ranged", "exact"),
            Not("T.M", "u.M() // ranged", ""),
        ],
    },
    Case {
        lang: "go-spec-append",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                "package main\n\ntype T struct{}\n\nfunc (T) M() {}\n\ntype U struct{}\n\n\
                 func (U) M() {}\n\nfunc b() {\n\txs := append([]T{}, T{})\n\txs[0].M()\n}\n",
            ),
        ],
        checks: &[
            Has("T.M", "xs[0].M()", "exact"),
            Not("U.M", "xs[0].M()", ""),
        ],
    },
    Case {
        lang: "go-spec-min-max",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                "package main\n\ntype T struct{}\n\nfunc (T) M() {}\n\ntype D int\n\n\
                 func (D) M() {}\n\nfunc b() {\n\tmin(D(1), D(2)).M()\n}\n",
            ),
        ],
        checks: &[
            Has("D.M", "min(D(1), D(2)).M()", "exact"),
            Not("T.M", "min(D(1), D(2)).M()", ""),
        ],
    },
    Case {
        lang: "go-spec-errors",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                "package main\n\ntype MyErr struct{}\n\n\
                 func (MyErr) Error() string { return \"e\" }\n\n\
                 func fail() error { return MyErr{} }\n\nfunc errs() {\n\terr := fail()\n\
                 \t_ = err.Error()\n\tvar e2 error = MyErr{}\n\t_ = e2.Error()\n}\n",
            ),
        ],
        checks: &[
            Has("MyErr.Error", "err.Error()", "hierarchy"),
            Has("MyErr.Error", "e2.Error()", "hierarchy"),
        ],
    },
    Case {
        lang: "go-spec-conversions",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                "package main\n\ntype T struct{}\n\nfunc (T) M() {}\n\nfunc (*T) PM() {}\n\n\
                 type U struct{}\n\nfunc (U) M() {}\n\nfunc conv(p *T) {\n\t(*T)(p).PM()\n\
                 \tts := []U{{}}\n\t[1]U(ts)[0].M()\n}\n",
            ),
        ],
        checks: &[
            Has("T.PM", "(*T)(p).PM()", "exact"),
            Has("U.M", "[1]U(ts)[0].M()", "exact"),
            Not("T.M", "[1]U(ts)[0].M()", ""),
        ],
    },
    Case {
        lang: "go-spec-func-literal",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                "package main\n\ntype T struct{}\n\nfunc (T) M() {}\n\ntype U struct{}\n\n\
                 func (U) M() {}\n\nfunc lit() {\n\tg := func() U { return U{} }\n\tg().M()\n}\n",
            ),
        ],
        checks: &[Has("U.M", "g().M()", "exact"), Not("T.M", "g().M()", "")],
    },
    Case {
        lang: "go-spec-method-value",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                "package main\n\ntype I interface{ M() }\n\ntype U struct{}\n\nfunc (U) M() {}\n\n\
                 func mv() {\n\tvar i I = U{}\n\tg := i.M\n\tg()\n}\n",
            ),
        ],
        checks: &[
            Has("I.M", "g := i.M", "exact"),
            Has("U.M", "g := i.M", "hierarchy"),
        ],
    },
    Case {
        lang: "go-spec-blank",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                "package main\n\ntype I interface{ M() }\n\ntype T struct{}\n\nfunc (*T) M() {}\n\n\
                 var _ I = (*T)(nil)\n",
            ),
        ],
        checks: &[Has("T", "(*T)(nil)", "")],
    },
    // alias-1/2/3: a call through an alias of a declared type is exact.
    Case {
        lang: "go-spec-alias",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "lib/lib.go",
                "package lib\n\ntype Q struct{}\n\nfunc (Q) M() {}\n",
            ),
            (
                "main.go",
                "package main\n\nimport \"example.com/m/lib\"\n\ntype T struct{}\n\nfunc (T) M() {}\n\n\
                 type List[E any] struct{}\n\nfunc (l *List[E]) Push(e E) {}\n\n\
                 type AT = T\n\ntype PT = *T\n\ntype LQ = lib.Q\n\ntype Lst[E any] = List[E]\n\n\
                 func f() {\n\tvar a AT\n\ta.M() // alias-1\n\tvar p PT\n\tp.M() // alias-1p\n\
                 \tvar q LQ\n\tq.M() // alias-2\n\tvar l Lst[int]\n\tl.Push(1) // alias-3\n}\n",
            ),
        ],
        checks: &[
            Has("T.M", "a.M() // alias-1", "exact"),
            Has("T.M", "p.M() // alias-1p", "exact"),
            Has("Q.M", "q.M() // alias-2", "exact"),
            Has("List.Push", "l.Push(1) // alias-3", "exact"),
        ],
    },
    // typedef-2/3: a defined type over an interface keeps its methods, over a struct its fields.
    Case {
        lang: "go-spec-typedef",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                "package main\n\ntype F struct{}\n\nfunc (F) M() {}\n\ntype T struct{ f F }\n\n\
                 func (T) M() {}\n\ntype I interface{ M() }\n\ntype J I\n\ntype D2 T\n\n\
                 func f() {\n\tvar j J = T{}\n\tj.M() // typedef-2\n\tvar d D2\n\td.f.M() // typedef-3\n}\n",
            ),
        ],
        checks: &[
            Has("I.M", "j.M() // typedef-2", "exact"),
            Has("T.M", "j.M() // typedef-2", "hierarchy"),
            Has("F.M", "d.f.M() // typedef-3", "exact"),
            Not("T.M", "d.f.M() // typedef-3", ""),
        ],
    },
    // types-2: `(T)` denotes T.
    Case {
        lang: "go-spec-paren-type",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                "package main\n\ntype T struct{}\n\nfunc (T) M() {}\n\n\
                 func f() {\n\tvar p (T)\n\tp.M() // paren\n}\n",
            ),
        ],
        checks: &[Has("T.M", "p.M() // paren", "exact")],
    },
    // implementing-1, satisfying-1: a method of another signature does not satisfy the interface.
    Case {
        lang: "go-spec-signature",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                "package main\n\ntype I interface{ M() }\n\ntype T struct{}\n\nfunc (T) M() {}\n\n\
                 type Wrong struct{}\n\nfunc (Wrong) M(int) {}\n\n\
                 func f(i I) {\n\ti.M() // sig-iface\n}\n\n\
                 func g[P I](p P) {\n\tp.M() // sig-param\n}\n",
            ),
        ],
        checks: &[
            Has("T.M", "i.M() // sig-iface", "hierarchy"),
            Not("Wrong.M", "i.M() // sig-iface", ""),
            Has("T.M", "p.M() // sig-param", "hierarchy"),
            Not("Wrong.M", "p.M() // sig-param", ""),
        ],
    },
    // general-iface-1: a constraint with type terms admits only types written over them.
    Case {
        lang: "go-spec-type-set",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                "package main\n\ntype Num interface {\n\t~int | ~int64\n\tM()\n}\n\ntype D int\n\n\
                 func (D) M() {}\n\ntype S struct{}\n\nfunc (S) M() {}\n\n\
                 func g[P Num](p P) {\n\tp.M() // set\n}\n",
            ),
        ],
        checks: &[
            Has("D.M", "p.M() // set", "hierarchy"),
            Not("S.M", "p.M() // set", ""),
        ],
    },
    // basic-2: an interface literal as a parameter type is an interface of its own.
    Case {
        lang: "go-spec-iface-literal",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                "package main\n\ntype T struct{}\n\nfunc (T) M() {}\n\n\
                 func f(x interface{ M() }) {\n\tx.M() // lit\n}\n",
            ),
        ],
        checks: &[Has("T.M", "x.M() // lit", "hierarchy")],
    },
    // embedded-iface-1, selectors-4: a call through an outer interface, or a struct embedding
    // one, is the embedded interface's method itself.
    Case {
        lang: "go-spec-embedded-iface",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                "package main\n\ntype R interface{ Read() }\n\ntype RW interface {\n\tR\n\tWrite()\n}\n\n\
                 type SI struct{ R }\n\ntype F struct{}\n\nfunc (F) Read() {}\n\nfunc (F) Write() {}\n\n\
                 func f(rw RW, s SI) {\n\trw.Read() // outer\n\ts.Read() // strukt\n}\n",
            ),
        ],
        checks: &[
            Has("R.Read", "rw.Read() // outer", "exact"),
            Has("F.Read", "rw.Read() // outer", "hierarchy"),
            Has("R.Read", "s.Read() // strukt", "exact"),
        ],
    },
    // function-2: a call of a struct field of function type is no call of the package function.
    Case {
        lang: "go-spec-func-field",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                "package main\n\nfunc Fn() {}\n\ntype H struct{ Fn func() }\n\n\
                 func f(h H) {\n\th.Fn() // field\n\tFn() // free\n}\n",
            ),
        ],
        checks: &[
            Not("Fn", "h.Fn() // field", ""),
            Has("Fn", "Fn() // free", "exact"),
        ],
    },
    // constraint-1, constraint-2: an inline constraint and a core type give a parameter's value
    // the constraint's methods.
    Case {
        lang: "go-spec-constraint",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                "package main\n\ntype I interface{ M() }\n\ntype T struct{}\n\nfunc (T) M() {}\n\n\
                 func inline[P interface{ M() }](p P) {\n\tp.M() // inl\n}\n\n\
                 func core[S ~[]E, E I](s S) {\n\ts[0].M() // core\n}\n",
            ),
        ],
        checks: &[
            Has("T.M", "p.M() // inl", "hierarchy"),
            Not("I.M", "p.M() // inl", ""),
            Has("I.M", "s[0].M() // core", "exact"),
            Has("T.M", "s[0].M() // core", "hierarchy"),
        ],
    },
    // instantiation-4, -5, -6: an instantiated function used as a value, a field and a method
    // result typed by a parameter of an instance.
    Case {
        lang: "go-spec-instantiation",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                "package main\n\ntype T struct{}\n\nfunc (T) M() {}\n\ntype U struct{}\n\nfunc (U) M() {}\n\n\
                 func Map[E, R any](xs []E) []R { return nil }\n\n\
                 type Pair[K, V any] struct {\n\tk K\n\tv V\n}\n\n\
                 type List[E any] struct{ items []E }\n\nfunc (l *List[E]) Get() E { return l.items[0] }\n\n\
                 func f() {\n\tg := Map[int, int] // val\n\t_ = g\n\tp := Pair[int, U]{}\n\tp.v.M() // fld\n\
                 \tvar l List[U]\n\tl.Get().M() // res\n}\n",
            ),
        ],
        checks: &[
            Has("Map", "g := Map[int, int] // val", "exact"),
            Has("U.M", "p.v.M() // fld", "exact"),
            Not("T.M", "p.v.M() // fld", ""),
            Has("U.M", "l.Get().M() // res", "exact"),
            Not("T.M", "l.Get().M() // res", ""),
        ],
    },
    // Inference: a generic call is typed by its arguments.
    Case {
        lang: "go-spec-inference",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "util/util.go",
                "package util\n\nfunc Last[E any](s []E) E { return s[0] }\n",
            ),
            (
                "main.go",
                "package main\n\nimport \"example.com/m/util\"\n\ntype T struct{}\n\nfunc (T) M() {}\n\ntype U struct{}\n\nfunc (U) M() {}\n\n\
                 type Point []int32\n\nfunc (Point) String() string { return \"\" }\n\ntype Box[V any] struct{ v V }\n\n\
                 func Id[P any](p P) P { return p }\n\
                 func First[E any](s []E) E { return s[0] }\n\
                 func Scale[S ~[]E, E ~int32](s S, c E) S { return s }\n\
                 func Get[V any](m map[string]V) V { var v V; return v }\n\
                 func Unbox[V any](b *Box[V]) V { return b.v }\n\n\
                 func f() {\n\tt := T{}\n\tu := U{}\n\tId(t).M() // id\n\tFirst([]U{{}}).M() // first\n\
                 \t_ = Scale(Point{1}, 2).String() // scale\n\tGet(map[string]T{\"a\": {}}).M() // get\n\
                 \tUnbox(&Box[U]{}).M() // unbox\n\tx := Id(u)\n\tx.M() // local\n\
                 \ta, b := Id(t), Id(u)\n\t_ = a\n\tb.M() // two\n\tutil.Last([]T{{}}).M() // pkg\n}\n",
            ),
        ],
        checks: &[
            Has("T.M", "Id(t).M() // id", "exact"),
            Not("U.M", "Id(t).M() // id", ""),
            Has("U.M", "First([]U{{}}).M() // first", "exact"),
            Not("T.M", "First([]U{{}}).M() // first", ""),
            Has(
                "Point.String",
                "Scale(Point{1}, 2).String() // scale",
                "exact",
            ),
            Has("T.M", "Get(map[string]T{\"a\": {}}).M() // get", "exact"),
            Not("U.M", "Get(map[string]T{\"a\": {}}).M() // get", ""),
            Has("U.M", "Unbox(&Box[U]{}).M() // unbox", "exact"),
            Not("T.M", "Unbox(&Box[U]{}).M() // unbox", ""),
            Has("U.M", "x.M() // local", "exact"),
            Not("T.M", "x.M() // local", ""),
            Not("T.M", "b.M() // two", ""),
            Has("T.M", "util.Last([]T{{}}).M() // pkg", "exact"),
        ],
    },
    // A vendored import is the copy under `vendor/`.
    Case {
        lang: "go-spec-vendor",
        files: &[
            (
                "go.mod",
                "module example.com/m\n\ngo 1.22\n\nrequire example.com/dep v1.0.0\n",
            ),
            (
                "vendor/example.com/dep/dep.go",
                "package dep\n\nfunc Do() {}\n",
            ),
            (
                "main.go",
                "package main\n\nimport \"example.com/dep\"\n\nfunc main() {\n\tdep.Do() // ven\n}\n",
            ),
        ],
        checks: &[Has("Do", "dep.Do() // ven", "exact")],
    },
    // B1: another module of the root (go.work, `replace`) is the repository's.
    Case {
        lang: "go-rules-several-modules",
        files: &[
            ("go.work", "go 1.22\n\nuse (\n\t./a\n\t./b\n)\n"),
            (
                "a/go.mod",
                "module example.com/a\n\ngo 1.22\n\nrequire example.com/b v0.0.0\n\nreplace example.com/b => ../b\n",
            ),
            (
                "a/main.go",
                "package main\n\nimport \"example.com/b/store\"\n\nfunc main() {\n\te := store.Open()\n\te.Get()\n}\n",
            ),
            ("b/go.mod", "module example.com/b\n\ngo 1.22\n"),
            (
                "b/store/store.go",
                "package store\n\ntype DB struct{}\n\nfunc (d *DB) Get() {}\n\nfunc Open() *DB { return &DB{} }\n",
            ),
        ],
        checks: &[
            Has("DB.Get", "e.Get()", "exact: DB"),
            Has("Open", "store.Open()", "exact"),
        ],
    },
    // B3: a dot import's functions and variables type their values.
    Case {
        lang: "go-rules-dot-import-values",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "svc/svc.go",
                "package svc\n\ntype Client struct{}\n\nfunc (c *Client) Do() {}\n\nfunc New() (*Client, error) { return &Client{}, nil }\n\nvar Default = &Client{}\n",
            ),
            (
                "main.go",
                r#"package main

import . "example.com/m/svc"

func main() {
	c, _ := New()
	c.Do() // new
	Default.Do()
	go func() { c.Do() /* closure */ }()
}
"#,
            ),
        ],
        checks: &[
            Has("Client.Do", "// new", "exact: Client"),
            Has("Client.Do", "Default.Do()", "exact: Client"),
            Has("Client.Do", "/* closure */", "exact: Client"),
        ],
    },
    // C1: without go.mod, a standard-library path is no directory of the root.
    Case {
        lang: "go-rules-gopath-standard-library",
        files: &[
            (
                "http/client.go",
                "package http\n\ntype Client struct{}\n\nfunc (c *Client) Do(r int) {}\n",
            ),
            (
                "cmd/main.go",
                "package main\n\nimport \"net/http\"\n\nfunc main() {\n\tc := &http.Client{}\n\tc.Do(nil)\n}\n",
            ),
        ],
        checks: &[Not("Client.Do", "c.Do(nil)", "exact")],
    },
    // C2: grouped named results share their type; a raw string's `. "path"` line is no dot
    // import; an external test package (`package svc_test`) calls its own function.
    Case {
        lang: "go-rules-results-raw-strings-test-packages",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "svc/svc.go",
                "package svc\n\ntype DB struct{}\n\nfunc (d *DB) Get() {}\n\nfunc Open() (db, cache *DB) { return &DB{}, &DB{} }\n\nfunc helper() {}\n\nfunc Use() { helper() /* svc */ }\n",
            ),
            (
                "svc/svc_ext_test.go",
                "package svc_test\n\nimport \"testing\"\n\nfunc helper() {}\n\nfunc TestX(t *testing.T) { helper() /* ext */ }\n",
            ),
            (
                "app/main.go",
                r#"package main

import "example.com/m/svc"

var tmpl = `
. "example.com/m/svc"
`

func helper() {}

func Use() { helper() /* app */ }

func main() {
	d, _ := svc.Open()
	d.Get()
}
"#,
            ),
        ],
        checks: &[
            Has("DB.Get", "d.Get()", "exact: DB"),
            Has("svc/svc.go helper", "/* svc */", "exact"),
            Not("svc/svc.go helper", "/* ext */", ""),
            Not("svc/svc.go helper", "/* app */", ""),
        ],
    },
    // A lone or first range variable: a channel's element (as a receive is), a map's key, an
    // iterator's first value; a slice's index and `range 2`'s integer are untyped yet hide the
    // package's `i`.
    Case {
        lang: "go-rules-range-keys",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.23\n"),
            (
                "main.go",
                r#"package main

import "iter"

type A struct{}

func (a *A) Do() {}

type B struct{}

func (b *B) Do() {}

var i = &A{}

func ranges(in chan *B, m map[*B]*A, bs []*B, f func(yield func(*B, int) bool), s iter.Seq2[*B, *A]) {
	ch := make(chan *B, 1)
	r := <-ch
	r.Do() // received
	for c := range ch {
		c.Do() // made chan
	}
	for c := range in {
		c.Do() // chan param
	}
	for k := range m {
		k.Do() // lone key
	}
	for k, v := range m {
		k.Do() // first key
		v.Do() // map value
	}
	for i := range bs {
		bs[i].Do() // by index
	}
	for i := range 2 {
		_ = i
	}
	for b := range f {
		b.Do() // func iterator
	}
	for b, a := range s {
		b.Do() // seq key
		a.Do() // seq value
	}
	i.Do() // package var
}
"#,
            ),
        ],
        checks: &[
            Has("B.Do", "// made chan", "exact: B"),
            Has("B.Do", "// received", "exact: B"),
            Not("A.Do", "// received", ""),
            Has("B.Do", "// chan param", "exact: B"),
            Has("B.Do", "// lone key", "exact: B"),
            Has("B.Do", "// first key", "exact: B"),
            Has("A.Do", "// map value", "exact: A"),
            Has("B.Do", "// by index", "exact: B"),
            Has("B.Do", "// func iterator", "exact: B"),
            Has("B.Do", "// seq key", "exact: B"),
            Has("A.Do", "// seq value", "exact: A"),
            Has("A.Do", "// package var", "exact: A"),
            Not("A.Do", "// made chan", ""),
            Not("A.Do", "// lone key", ""),
            Not("A.Do", "// first key", ""),
            Not("A.Do", "// by index", ""),
            Not("A.Do", "// func iterator", ""),
            Not("A.Do", "// seq key", ""),
            Not("B.Do", "// map value", ""),
            Not("B.Do", "// seq value", ""),
            Not("B.Do", "// package var", ""),
        ],
    },
    // An index or slice expression is an element (a map's value) of its operand, however that
    // is typed: a parameter, a field, a result, a package variable, a defined `type Bs []*B`.
    // A generic `[]T`'s element stays untyped.
    Case {
        lang: "go-rules-index-receivers",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.23\n"),
            (
                "main.go",
                r#"package main

type A struct{}

func (a *A) Do() {}

type B struct{}

func (b *B) Do() {}

type Bs []*B

type Holder struct {
	items []*B
	inner *A
}

var all = []*B{{}}

func list() []*B { return []*B{{}} }

func pick[T interface{ Do() }](xs []T) {
	xs[0].Do() // generic
}

func index(bs []*B, arr [2]*B, grid [][]*B, m map[string]*B, h *Holder, named Bs, hs []*Holder) {
	bs[0].Do()      // slice elem
	arr[1].Do()     // array elem
	grid[0][0].Do() // grid elem
	m["k"].Do()     // map elem
	v, ok := m["k"]
	_ = ok
	v.Do() // comma ok
	x := bs[0]
	x.Do()          // init elem
	bs[1:][0].Do()  // resliced
	h.items[0].Do() // field elem
	list()[0].Do()  // result elem
	all[0].Do()     // package elem
	named[0].Do()   // named elem
	for _, n := range named {
		n.Do() // named range
	}
	hs[0].inner.Do() // elem field
	lit := map[*B]int{{}: 1}
	for k := range lit {
		k.Do() // literal key
	}
}
"#,
            ),
        ],
        checks: &[
            Has("B.Do", "// slice elem", "exact: B"),
            Has("B.Do", "// array elem", "exact: B"),
            Has("B.Do", "// grid elem", "exact: B"),
            Has("B.Do", "// map elem", "exact: B"),
            Has("B.Do", "// comma ok", "exact: B"),
            Has("B.Do", "// init elem", "exact: B"),
            Has("B.Do", "// resliced", "exact: B"),
            Has("B.Do", "// field elem", "exact: B"),
            Has("B.Do", "// result elem", "exact: B"),
            Has("B.Do", "// package elem", "exact: B"),
            Has("B.Do", "// named elem", "exact: B"),
            Has("B.Do", "// named range", "exact: B"),
            Has("A.Do", "// elem field", "exact: A"),
            Has("B.Do", "// literal key", "exact: B"),
            Not("A.Do", "// slice elem", ""),
            Not("A.Do", "// array elem", ""),
            Not("A.Do", "// grid elem", ""),
            Not("A.Do", "// comma ok", ""),
            Not("A.Do", "// field elem", ""),
            Not("A.Do", "// named range", ""),
            Not("A.Do", "// literal key", ""),
            Not("B.Do", "// elem field", ""),
            Not("A.Do", "// generic", "exact"),
            // An inline constraint's implementers are listed (constraint-1).
            Has("B.Do", "// generic", "hierarchy"),
        ],
    },
    // An explicit import name wins even when it equals the guess from the path
    // (`ship "…/ship-svc"` declaring `package shipping`).
    Case {
        lang: "go-rules-import-name-equal-to-guess",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "billing/c.go",
                "package billing\n\ntype Client struct{}\n\nfunc (c *Client) Send() {}\n",
            ),
            (
                "ship-svc/c.go",
                "package shipping\n\ntype Client struct{}\n\nfunc (c *Client) Send() {}\n",
            ),
            (
                "main.go",
                r#"package main

import (
	"example.com/m/billing"
	ship "example.com/m/ship-svc"
)

func main() {
	b := &billing.Client{}
	b.Send()
	s := &ship.Client{}
	s.Send()
}
"#,
            ),
        ],
        checks: &[
            Has("ship-svc/c.go Client.Send", "s.Send()", "exact"),
            Not("ship-svc/c.go Client.Send", "b.Send()", ""),
            Has("billing/c.go Client.Send", "b.Send()", "exact"),
            Not("billing/c.go Client.Send", "s.Send()", ""),
        ],
    },
    // A variadic `xs ...Bs` is a `[]Bs` in the body: its element is a `Bs`.
    Case {
        lang: "go-rules-variadic-parameters",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                r#"package main

type B struct{}

func (b *B) Do() {}

type Bs []*B

func (s Bs) Do() {}

func f(xs ...Bs) {
	xs[0].Do() // vari index
	for _, x := range xs {
		x.Do() // vari range
	}
	xs[0][0].Do() // vari elem elem
}

func g(bs ...*B) {
	for _, b := range bs {
		b.Do() // vari ptr
	}
}

func main() { f(Bs{&B{}}); g(&B{}) }
"#,
            ),
        ],
        checks: &[
            Has("Bs.Do", "// vari index", "exact: Bs"),
            Has("Bs.Do", "// vari range", "exact: Bs"),
            Not("B.Do", "// vari index", ""),
            Not("B.Do", "// vari range", ""),
            Has("B.Do", "// vari elem elem", "exact: B"),
            Has("B.Do", "// vari ptr", "exact: B"),
        ],
    },
    // A file the build ignores (`//go:build ignore`, `package main`) does not name its directory's
    // package.
    Case {
        lang: "go-rules-build-ignored-file-names-no-package",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "shipping/gen.go",
                "//go:build ignore\n\npackage main\n\nfunc main() {}\n",
            ),
            (
                "shipping/shipping.go",
                r#"package shipping

type Client struct{}

func (c *Client) Send() {}

func New() *Client { return &Client{} }
"#,
            ),
            (
                "main.go",
                r#"package main

import "example.com/m/shipping"

type Client struct{}

func (c *Client) Send() {}

func main() {
	a := shipping.New()
	a.Send()               // via local
	shipping.New().Send() // via chain
	b := &Client{}
	b.Send()
}
"#,
            ),
        ],
        checks: &[
            Has("shipping/shipping.go Client.Send", "// via local", "exact"),
            Has("shipping/shipping.go Client.Send", "// via chain", "exact"),
            Not("shipping/shipping.go Client.Send", "b.Send()", ""),
        ],
    },
    // An embedded interface brings its whole method set at its own depth, nested embedding
    // included: `S.DoerXX` (depth 1) hides `S.Mid.Inner.Do` (depth 2); `go run` prints `Other`.
    Case {
        lang: "go-rules-embedded-interface-method-set-depth",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                r#"package main

import "fmt"

type Inner struct{}

func (Inner) Do() { fmt.Println("Inner") }

type Other struct{}

func (Other) Do() { fmt.Println("Other") }

type Doer interface{ Do() }
type DoerX interface{ Doer }
type DoerXX interface{ DoerX }

type Mid struct{ Inner }

type S struct {
	DoerXX
	Mid
}

type D struct{ Mid }

func main() {
	s := S{DoerXX: Other{}}
	s.Do() // nested ifc
	var d D
	d.Do() // promoted
}
"#,
            ),
        ],
        checks: &[
            Not("Inner.Do", "// nested ifc", "exact"),
            Has("Inner.Do", "// nested ifc", "hierarchy"),
            Has("Doer.Do", "// nested ifc", "exact"),
            Has("Inner.Do", "// promoted", "exact: D"),
        ],
    },
    // A local is found by its written name even where a type of its name in another, loaded
    // package pins the name (x/tools `res, err := st.inlineCall(); res.old.Parent()`).
    Case {
        lang: "go-rules-local-named-like-another-package-type",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.23\n"),
            (
                "cursor/cursor.go",
                "package cursor\n\ntype Cursor struct{}\n\nfunc (c Cursor) Parent() Cursor { return c }\n",
            ),
            (
                "other/other.go",
                r#"package other

import "example.com/m/cursor"

type res struct{ old int }

func F(c cursor.Cursor) {
	_ = res{}
	c.Parent()
}
"#,
            ),
            (
                "main.go",
                r#"package main

import "example.com/m/cursor"

type result struct{ old cursor.Cursor }

func run() (*result, error) { return &result{}, nil }

func main() {
	res, err := run()
	if err != nil {
		return
	}
	res.old.Parent() // local named like a type
}
"#,
            ),
        ],
        checks: &[Has(
            "Cursor.Parent",
            "// local named like a type",
            "exact: Cursor (field .old)",
        )],
    },
    // An alias `type BsA = []*B` is the slice; an array length may be a spaced expression.
    Case {
        lang: "go-rules-alias-collections-and-array-lengths",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                r#"package main

type B struct{}

func (b *B) Do() {}

type BsA = []*B
type Arr [2 * 2]*B

func f(a BsA, ar Arr) {
	for _, b := range a {
		b.Do() // alias range
	}
	a[0].Do()  // alias index
	ar[0].Do() // spaced array
}

func main() { f(BsA{&B{}}, Arr{}) }
"#,
            ),
        ],
        checks: &[
            Has("B.Do", "// alias range", "exact: B"),
            Has("B.Do", "// alias index", "exact: B"),
            Has("B.Do", "// spaced array", "exact: B"),
        ],
    },
    // A type parameter hides the package type of its name: a value of it is its constraint's.
    Case {
        lang: "go-rules-type-parameter-hides-a-type",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                r#"package main

type T struct{}

func (t *T) Do() {}

type Doer interface{ Do() }

func first[T Doer](xs []T) {
	xs[0].Do() // tp index
	y := xs[0]
	y.Do() // tp local
}

func one[T Doer](x T) {
	x.Do() // tp param
}

func main() {
	first([]*T{{}})
	one(&T{})
	var t T
	t.Do() // struct
}
"#,
            ),
        ],
        checks: &[
            Not("T.Do", "// tp index", "exact"),
            Not("T.Do", "// tp local", "exact"),
            Not("T.Do", "// tp param", "exact"),
            Has("T.Do", "// tp param", "hierarchy"),
            Has("Doer.Do", "// tp param", "exact: Doer"),
            Has("T.Do", "// struct", "exact: T"),
        ],
    },
    // A bare name's call on an outside type (`types.Object`) may be that type's method.
    Case {
        lang: "go-rules-bare-name-on-an-outside-type",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "main.go",
                r#"package main

import "go/types"

type V struct{}

func (V) Type() int { return 0 }

func h(p types.Object, v V) {
	_ = p.Type() // outside type
	_ = v.Type() // own type
}

func main() { h(types.NewLabel(0, nil, "l"), V{}) }
"#,
            ),
        ],
        checks: &[
            Not("Type", "// outside type", "exact"),
            Has("Type", "// outside type", "probable"),
            Has("Type", "// own type", "exact: V"),
        ],
    },
    // A cgo preamble's `typedef` is no declaration: the dot import after it counts.
    Case {
        lang: "go-rules-cgo-preamble-before-a-dot-import",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.22\n"),
            (
                "e/e.go",
                "package e\n\ntype B struct{}\n\nfunc (b *B) Do() {}\n\nfunc New() *B { return &B{} }\n",
            ),
            (
                "c/c.go",
                r#"package c

/*
typedef int myint;
*/
import "C"

import (
	. "example.com/m/e"
)

func F() {
	New().Do() // after cgo preamble
}
"#,
            ),
        ],
        checks: &[Has("B.Do", "// after cgo preamble", "exact: B")],
    },
    // Without go.mod, `uuid` (Go 1.27) is a standard-library path, no directory of the root.
    Case {
        lang: "go-rules-gopath-standard-library-uuid",
        files: &[
            (
                "uuid/u.go",
                r#"package uuid

type UUID [16]byte

func (u UUID) Compare(v UUID) int { return 0 }

func New() UUID { return UUID{} }
"#,
            ),
            (
                "cmd/main.go",
                "package main\n\nimport \"uuid\"\n\nfunc main() {\n\tu := uuid.New()\n\t_ = u.Compare(u)\n}\n",
            ),
        ],
        checks: &[Not("UUID.Compare", "u.Compare(u)", "exact")],
    },
    // A constraint is read from the tree: over several lines or past the signature's cut.
    Case {
        lang: "go-rules-constraint-from-tree",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.23\n"),
            (
                "g.go",
                r#"package g

type A struct{}

func (a *A) Do() {}

type MyInt int

func (m MyInt) Do() {}

func P1[T interface{ Do() }](x T) { x.Do() } // p1

func P2[T interface {
	Do()
}](x T) {
	x.Do() // p2
}

func P6[TheFirstTypeParameterWithAVeryLongNameIndeed any, TheSecondTypeParameterWithAnEvenLongerNameThanTheFirstOne any, TheThirdTypeParameterStillBeforeTheCut any, T interface{ Do() }](x T) {
	x.Do() // p6
}

func P7[K comparable, V interface{ Do() }](k K, v V) { v.Do() } // p7

func P3[T interface{ ~int | ~int8; Do() }](x T) { x.Do() } // p3

func F2(x interface{ ~int | ~int8; Do() }) { x.Do() } // f2
"#,
            ),
        ],
        checks: &[
            Has("MyInt.Do", "// p2", "hierarchy"),
            Has("A.Do", "// p2", "hierarchy"),
            Has("MyInt.Do", "// p6", "hierarchy"),
            Has("MyInt.Do", "// p1", "hierarchy"),
            Has("A.Do", "// p1", "hierarchy"),
            Has("MyInt.Do", "// p7", "hierarchy"),
            Has("MyInt.Do", "// p3", "hierarchy"),
            Has("MyInt.Do", "// f2", "hierarchy"),
            Not("A.Do", "// p3", ""),
            Not("A.Do", "// f2", ""),
        ],
    },
    Case {
        lang: "rust-review-let-scope",
        files: &[(
            "src/lib.rs",
            r#"pub fn total(x: i32) -> i32 { x }
pub fn items() -> Vec<i32> { vec![] }
pub fn step() -> Option<i32> { None }
pub fn a() -> i32 {
    let total = total(1); // init-let
    total
}
pub fn d() -> i32 {
    if let Some(total) = Some(total(3)) { // init-iflet
        return total;
    }
    0
}
pub fn e() {
    while let Some(step) = step() { // init-while
        let _ = step;
    }
    for items in items() { // init-for
        let _ = items;
    }
}
pub fn g() -> i32 {
    let total = |x: i32| x;
    total(4) // closure-call
}
pub struct Order;
pub struct Bill;
impl Order {
    pub fn sum(&self) -> Bill { Bill }
}
impl Bill {
    pub fn sum(&self) -> u32 { 0 }
}
pub fn s(x: Order) {
    let x = x.sum(); // sh-recv
    x.sum(); // sh-after
}
"#,
        )],
        checks: &[
            Has("total", "// init-let", "exact"),
            Has("total", "// init-iflet", "exact"),
            Has("step", "// init-while", "exact"),
            Has("items", "// init-for", "exact"),
            Has("Order.sum", "// sh-recv", "exact: Order"),
            Not("Bill.sum", "// sh-recv", ""),
            Not("total", "// closure-call", ""),
            Has("Bill.sum", "// sh-after", "exact: Bill"),
        ],
    },
    Case {
        lang: "go-binding-scope",
        files: &[
            ("go.mod", "module example.com/m\n\ngo 1.23\n"),
            (
                "g.go",
                r#"package g

type Order struct{}
type Bill struct{}

func (o Order) Sum() Bill { return Bill{} }
func (b Bill) Sum() int   { return 0 }

func config() int  { return 1 }
func items() []int { return nil }
func step() int    { return 0 }

func a() int {
	config := config() // init-short
	return config
}
func b() int {
	var items = items() // init-var
	return len(items)
}
func c() {
	if v := step(); v > 0 { // init-if
		_ = v
	}
}
func d() {
	for items := range items() { // init-range
		_ = items
	}
}
func e(x Order) {
	x := x.Sum() // sh-recv
	x.Sum()      // sh-after
}
"#,
            ),
        ],
        checks: &[
            Has("config", "// init-short", "exact"),
            Has("items", "// init-var", "exact"),
            Has("step", "// init-if", "exact"),
            Has("items", "// init-range", "exact"),
            Has("Order.Sum", "// sh-recv", "exact: Order"),
            Not("Bill.Sum", "// sh-recv", ""),
            Has("Bill.Sum", "// sh-after", "exact: Bill"),
        ],
    },
    Case {
        lang: "rust-review-static-trait-fn",
        files: &[(
            "src/lib.rs",
            r#"pub struct Input;
pub trait Parse {
    fn parse(i: &Input) -> Self;
}
pub struct Order;
impl Parse for Order {
    fn parse(_i: &Input) -> Self { Order }
}
pub fn run(input: Input) -> Order {
    let o: Order = Parse::parse(&input); // static-local
    o
}
pub fn run2(input: &Input) -> Order {
    Parse::parse(input) // static-tail
}
pub trait Base {
    fn name(&self) {}
}
pub trait Label: Base {}
impl Base for Order {
    fn name(&self) {}
}
impl Label for Order {}
pub fn sup(o: &Order) {
    Label::name(o); // via-super
}
"#,
        )],
        checks: &[
            Has("Parse.parse", "// static-local", ""),
            Has("Parse.parse", "// static-tail", ""),
            Has("Order.parse", "// static-local", ""),
            Has("Order.parse", "// static-tail", ""),
            Not("Order.parse", "// static-tail", "exact"),
            Has("Order.name", "// via-super", "exact: Order"),
            Has("Base.name", "// via-super", "hierarchy"),
        ],
    },
    Case {
        lang: "rust-review-collection-own",
        files: &[(
            "src/lib.rs",
            r#"pub struct Order;
impl Order {
    pub fn len(&self) -> usize { 0 }
    pub fn clear(&mut self) {}
    pub fn next(&self) -> u32 { 1 }
    pub fn total(&self) -> u32 { 0 }
}
pub fn f(mut orders: Vec<Order>, o: Order, xs: &[Order]) {
    orders.clear(); // vec-clear
    orders.len(); // vec-len
    xs.iter().next(); // slice-next
    o.len(); // own-len
    orders[0].total(); // idx-total
}
"#,
        )],
        checks: &[
            Has("Order.clear", "// vec-clear", "probable"),
            Has("Order.len", "// vec-len", "probable"),
            Has("Order.next", "// slice-next", "probable"),
            Has("Order.len", "// own-len", "exact"),
            Has("Order.total", "// idx-total", "exact"),
        ],
    },
    Case {
        lang: "rust-review-method-projection",
        files: &[(
            "src/lib.rs",
            r#"pub struct Output;
impl Output { pub fn total(&self) -> u32 { 0 } }
pub struct Order;
impl Order { pub fn total(&self) -> u32 { 0 } }
pub trait Make {
    type Output;
    fn make(&self) -> Self::Output;
}
pub struct M;
impl Make for M {
    type Output = Order;
    fn make(&self) -> Order { Order }
}
pub struct Runner;
impl Runner {
    pub fn run<P: Make>(&self, p: &P) -> P::Output { p.make() }
}
pub fn free<P: Make>(p: &P) -> P::Output { p.make() }
pub fn f(r: Runner, m: M) {
    r.run(&m).total(); // method-proj
    free(&m).total(); // free-proj
}
"#,
        )],
        checks: &[
            Not("Output.total", "// method-proj", "exact"),
            Has("Order.total", "// free-proj", "exact: Order"),
            Not("Output.total", "// free-proj", ""),
        ],
    },
    Case {
        lang: "rust-review-macro-rules-pick",
        files: &[(
            "src/lib.rs",
            r#"pub struct Out;
impl Out {
    pub fn flush(&self) {}
    pub fn write(&self, _v: u32) {}
    pub fn save(&self) {}
    pub fn load(&self) {}
    pub fn total(&self) {}
}
macro_rules! emit {
    ($w:expr, flush) => { $w.flush() };
    ($w:expr, $v:expr $(,)?) => { $w.write($v) };
}
macro_rules! arrow {
    ($a:expr => $b:expr) => { $a.load() };
    ($a:expr) => { $a.save() }; // arrow-body
}
pub fn lit(out: Out) {
    emit!(out, flush); // l-literal
    emit!(out, 1); // l-value
    arrow!(out); // l-unread
}
pub mod m1 {
    macro_rules! go { ($r:expr) => { $r.save() }; }
    pub fn run(r: super::Out) { go!(r); } // l-m1
}
pub mod m2 {
    macro_rules! go { ($r:expr) => { $r.load() }; }
    pub fn run(r: super::Out) {
        go!(r); // l-m2
        other::go!(r); // l-foreign
    }
}
macro_rules! total_of {
    ($o:expr) => { $o.total() }; // l-body
}
pub fn twice(a: Out, b: Out) {
    total_of!(a);
    total_of!(b);
}
macro_rules! getter {
    ($n:ident) => { pub fn $n(&self) -> u32 { 0 } };
}
pub struct Other;
impl Other {
    getter!(size); // l-getter
}
pub fn sized(o: Other) {
    o.size(); // l-size
}
"#,
        )],
        checks: &[
            Has("Out.flush", "// l-literal", "exact"),
            Not("Out.write", "// l-literal", ""),
            Has("Out.write", "// l-value", "exact"),
            Not("Out.save", "// l-unread", "exact"),
            Has("Out.save", "// arrow-body", "probable"),
            Has("Out.save", "// l-m1", "exact"),
            Not("Out.save", "// l-m2", ""),
            Has("Out.load", "// l-m2", "exact"),
            Not("Out.load", "// l-foreign", ""),
            Has("Out.total", "// l-body", "probable"),
            Def("Other.size", "getter!(size)"),
            Has("Other.size", "// l-size", "exact"),
        ],
    },
    Case {
        lang: "rust-review-generic-later-use",
        files: &[(
            "src/lib.rs",
            r#"use std::fmt::Debug;
pub struct Order(pub u32);
impl Default for Order {
    fn default() -> Order { Order(0) }
}
impl Order {
    pub fn total(&self) -> u32 { self.0 }
}
pub struct Bill;
impl Bill {
    pub fn total(&self) -> u32 { 0 }
}
fn show<T: Debug>(_t: &T) {}
fn sink<T>(_t: T) {}
fn any(_t: &impl Debug) {}
fn take(_o: &Order) {}
pub fn later() {
    let a = Default::default(); // g-bound
    show(&a);
    let b = Default::default(); // g-param
    sink(b);
    let c = Default::default(); // g-impl
    any(&c);
    let d = Default::default(); // g-concrete
    take(&d);
}
pub fn branches(flag: bool, o: Option<Order>) -> u32 {
    let a = if flag { Order(2) } else { return 0 };
    a.total(); // d-return
    let b = match o {
        Some(_) => Order(1),
        None => panic!("no"),
    };
    b.total(); // d-panic
    let c = if flag { Order(3) } else { unreachable!() };
    c.total() // d-unreachable
}
"#,
        )],
        checks: &[
            Has("Order.default", "// g-bound", "probable"),
            Has("Order.default", "// g-param", "probable"),
            Has("Order.default", "// g-impl", "probable"),
            Has("Order.default", "// g-concrete", "exact"),
            Has("Order.total", "// d-return", "exact"),
            Has("Order.total", "// d-panic", "exact"),
            Has("Order.total", "// d-unreachable", "exact"),
            Not("Bill.total", "// d-return", ""),
        ],
    },
    Case {
        lang: "rust-review-pointer-clone",
        files: &[(
            "src/lib.rs",
            r#"use std::rc::Rc;
use std::sync::Arc;
pub struct Order(pub u32);
impl Clone for Order {
    fn clone(&self) -> Order { Order(self.0) }
}
impl Order {
    pub fn total(&self) -> u32 { self.0 }
}
pub struct Shop { pub best: Arc<Order> }
pub fn built(o: Order, p: Order) {
    let shared = Rc::new(o);
    let s2 = shared.clone(); // rc-new
    let s3 = s2.clone(); // rc-again
    s3.total(); // rc-total
    let b = Box::new(p);
    let _b2 = b.clone(); // box-new
}
pub fn written(x: Rc<Order>, y: &Arc<Order>, z: Box<Order>, o: &Order, s: Shop) {
    let _a = x.clone(); // rc-param
    let _b = y.clone(); // arc-param
    let _e = s.best.clone(); // arc-field
    let _c = z.clone(); // box-param
    let _d = o.clone(); // ref-param
    x.clone().total(); // rc-chain
}
"#,
        )],
        checks: &[
            Not("Order.clone", "// rc-new", ""),
            Not("Order.clone", "// rc-again", ""),
            Has("Order.total", "// rc-total", "exact"),
            Has("Order.clone", "// box-new", "exact"),
            Not("Order.clone", "// rc-param", ""),
            Not("Order.clone", "// arc-param", ""),
            Not("Order.clone", "// arc-field", ""),
            Has("Order.clone", "// box-param", "exact"),
            Has("Order.clone", "// ref-param", "exact"),
            Has("Order.total", "// rc-chain", "exact"),
        ],
    },
    Case {
        lang: "rust-review-deref-guesses",
        files: &[(
            "src/lib.rs",
            r#"use std::ops::{Deref, Index};
pub struct Order(pub u32);
impl Order {
    pub fn total(&self) -> u32 { self.0 }
    pub fn len(&self) -> usize { 0 }
    pub fn id(&self) -> u32 { 0 }
}
pub struct Handle(pub Order);
impl Handle {
    pub fn id(&self) -> u32 { 1 }
}
impl Deref for Handle {
    type Target = Order;
    fn deref(&self) -> &Order { &self.0 }
}
pub trait Describe {
    fn describe(&self) -> u32;
}
impl<T> Describe for T {
    fn describe(&self) -> u32 { 0 }
}
pub struct Other;
impl Other {
    pub fn describe(&self) -> u32 { 9 }
}
pub struct Hold(pub Other);
impl Deref for Hold {
    type Target = Other;
    fn deref(&self) -> &Other { &self.0 }
}
pub struct Grid(pub Vec<Order>);
impl Grid {
    pub fn total(&self) -> u32 { 0 }
}
impl Index<usize> for Grid {
    type Output = Order;
    fn index(&self, i: usize) -> &Order { &self.0[i] }
}
pub fn guesses(hold: Hold, hs: Vec<Handle>, h: Handle, g: Grid) {
    hold.describe(); // h-blanket
    hs.len(); // h-vec-len
    hs[0].total(); // h-idx-total
    hs[0].len(); // h-idx-len
    hs[1..].len(); // h-range-len
    h.total(); // h-total
    g[0].total(); // j-index
}
pub fn takes(_o: &Order) {}
pub fn coerce(h: Handle) {
    takes(&h); // h-coerce
    let takes = |_: &Handle| {};
    takes(&h); // h-closure
}
pub fn star(w: Handle) -> u32 {
    (*w).id() // d-star
}
"#,
        )],
        checks: &[
            Not("Other.describe", "// h-blanket", ""),
            Has("Describe.describe", "// h-blanket", "probable"),
            Has("Order.len", "// h-vec-len", "probable"),
            Has("Order.total", "// h-idx-total", "exact"),
            Has("Handle.deref", "// h-idx-total", "exact"),
            Has("Order.len", "// h-idx-len", "exact"),
            Has("Order.len", "// h-range-len", "probable"),
            Has("Order.total", "// h-total", "exact"),
            Not("Grid.total", "// j-index", ""),
            Has("Order.total", "// j-index", "exact"),
            Has("Handle.deref", "// h-coerce", "exact"),
            Not("Handle.deref", "// h-closure", ""),
            Has("Order.id", "// d-star", "exact"),
            NoOut("star", "Handle.id()"),
        ],
    },
    Case {
        lang: "rust-review-try-parse-assert",
        files: &[(
            "src/lib.rs",
            r#"use std::io;
use std::str::FromStr;
#[derive(Debug)]
pub enum Error { Io(io::Error), Empty }
impl From<io::Error> for Error {
    fn from(e: io::Error) -> Error { Error::Io(e) }
}
fn read() -> Result<String, io::Error> { Ok(String::new()) }
fn io_only() -> Result<String, io::Error> {
    let s = read()?; // k-io
    Ok(s)
}
fn mixed(s: Option<String>) -> Result<String, Error> {
    read()?; // k-real
    check("a")?; // k-same
    s.clone().ok_or(Error::Empty)?; // k-ok-val
    s.clone().ok_or_else(|| Error::Empty)?; // k-ok-or-else
    read().map_err(Error::Io)?; // k-map-err
    std::fs::read_to_string("a")?; // k-std
    Ok(String::new())
}
fn check(_s: &str) -> Result<(), Error> { Ok(()) }
pub struct Store;
impl Store {
    fn load(&self) -> Result<(), Error> {
        self.open()?; // k-self-same
        self.raw()?; // k-self-real
        Ok(())
    }
    fn open(&self) -> Result<(), Error> { Ok(()) }
    fn raw(&self) -> Result<(), io::Error> { Ok(()) }
}
#[derive(Default)]
pub struct Token;
impl FromStr for Token {
    type Err = Error;
    fn from_str(_s: &str) -> Result<Token, Error> { Ok(Token) }
}
impl PartialEq for Token {
    fn eq(&self, _o: &Token) -> bool { true }
}
pub struct Parser;
impl Parser {
    pub fn parse<T: Default>(&self) -> T { T::default() }
}
pub fn parses(p: Parser, s: &str, t: String) {
    p.parse::<Token>(); // p-own
    let _a = s.parse::<Token>(); // p-str
    let _b = t.parse::<Token>(); // p-string
    let _c = "x".parse::<Token>(); // p-lit
    let _d: Token = p.parse(); // p-let
}
#[test]
fn same() {
    let (a, b) = (Token, Token);
    let c = Token;
    assert_eq!(c, b); // a-eq
    assert_ne!(c, a, "x"); // a-ne
}
"#,
        )],
        checks: &[
            Not("Error.from", "// k-io", ""),
            Has("Error.from", "// k-real", "probable"),
            Not("Error.from", "// k-same", ""),
            Not("Error.from", "// k-ok-val", ""),
            Not("Error.from", "// k-ok-or-else", ""),
            Not("Error.from", "// k-map-err", ""),
            Has("Error.from", "// k-std", "probable"),
            Not("Error.from", "// k-self-same", ""),
            Has("Error.from", "// k-self-real", "probable"),
            Has("Token.from_str", "// p-own", "probable"),
            Not("Token.from_str", "// p-own", "exact"),
            Has("Token.from_str", "// p-str", "exact"),
            Has("Token.from_str", "// p-string", "exact"),
            Has("Token.from_str", "// p-lit", "exact"),
            Not("Token.from_str", "// p-let", "exact"),
            Has("Token.eq", "// a-eq", "exact"),
            Has("Token.eq", "// a-ne", "exact"),
        ],
    },
    Case {
        lang: "rust-review-specialised-impl",
        files: &[(
            "src/lib.rs",
            r#"pub trait Show {
    fn show(&self) -> u8 { 0 }
}
pub struct Wrap<T>(pub T);
impl Wrap<u8> {
    pub fn show(&self) -> u8 { 1 }
    pub fn only(&self) {}
}
impl<T> Show for Wrap<T> {}
pub struct Bag<T>(pub T);
impl<T> Bag<T> {
    pub fn show(&self) -> u8 { 1 }
}
impl<T> Show for Bag<T> {}
pub fn use_it(w: Wrap<u16>, v: Wrap<u8>, b: Bag<u8>) {
    w.show(); // trait-call
    v.only(); // only-call
    b.show(); // bag-call
}
"#,
        )],
        checks: &[
            Has("Show.show", "// trait-call", "probable"),
            Has("Wrap.show", "// trait-call", "probable"),
            Has("Wrap.only", "// only-call", "exact"),
            Has("Bag.show", "// bag-call", "exact"),
            Not("Show.show", "// bag-call", ""),
        ],
    },
    // React's hooks are typed by what `@types/react` declares.
    Case {
        lang: "typescript",
        files: &[(
            "src/app.tsx",
            "import React, { useRef, useState } from \"react\";\nexport class Store {\n  clear(): void {}\n}\nexport class Other {\n  clear(): void {}\n}\nexport function App() {\n  const ref = useRef<Store>(null);\n  ref.current?.clear();\n  const [st, setSt] = useState<Store | null>(null);\n  st!.clear();\n  const own = React.useRef(new Store());\n  own.current.clear( );\n  const other = useRef(new Other());\n  other.current.clear(  );\n  return null;\n}\n",
        )],
        checks: &[
            Has("Store.clear", "ref.current?.clear();", "exact"),
            Has("Store.clear", "st!.clear();", "exact"),
            Has("Store.clear", "own.current.clear( );", "exact"),
            Not("Store.clear", "other.current.clear(  );", ""),
        ],
    },
    // tsc: contextual typing, `return this`, the members of a returned object.
    Case {
        lang: "typescript",
        files: &[
            (
                "src/ctx.ts",
                r#"export class Ctx { clear(): void {} me() { return this; } }
export class Store { clear(): void {} }
export type Handler = (c: Ctx, next: () => void) => void;
export interface Opt { onError?: (c: Ctx) => void; nested: { deep(c: Ctx): void }; all: Handler[] }
export function use(o: Opt): void {}
export function wrap<T>(f: () => T): T { return f(); }
export function List(p: { onPick: (c: Ctx) => void }): any {}
export function brand<B>(v: Partial<B>): B;
export function brand<B, C>(v: C): B & C;
export function brand(v: unknown) { return v; }
"#,
            ),
            (
                "src/uses.tsx",
                r#"import { Ctx, Handler, List, Opt, Store, brand, use, wrap } from "./ctx";
export function mw(): Handler { return (c, next) => { c.clear(/*returned*/); }; }
export const mw2 = (): Handler => async (c) => { c.clear(/*arrow*/); };
export const o: Opt = {
  onError: (c) => c.clear(/*typed*/),
  nested: { deep(c) { c.clear(/*deep*/); } },
  all: [(c) => c.clear(/*element*/)],
};
type Props = { ctx: Ctx; st: Store };
const parts: (p: Props, n: number) => void = ({ ctx, st: kept }) => {
  ctx.clear(/*part*/);
  kept.clear(/*renamed*/);
};
export const each = (ps: Props[]) => ps.forEach(({ ctx }) => ctx.clear(/*each*/));
export const View: React.FC<Props> = ({ ctx }) => { ctx.clear(/*view*/); return null; };
function mk() {
  const ctx = new Ctx();
  return { ctx, st: new Store(), clear() {}, odd: foo() };
}
export class Uses {
  private held = new Map<string, Ctx>();
  private own = brand<Ctx>({});
  run() {
    use({ onError: (c) => c.clear(/*passed*/), nested: null!, all: [] });
    wrap(() => new Ctx()).clear(/*result*/);
    new Ctx().me().clear(/*this*/);
    const { ctx, odd } = mk();
    ctx.clear(/*picked*/);
    mk().st.clear(/*store*/);
    mk().clear(/*literal*/);
    this.own.clear(/*brand*/);
    this.held.clear(/*map*/);
    this.held = make();
    return <List onPick={(c) => c.clear(/*prop*/)} />;
  }
}
"#,
            ),
        ],
        checks: &[
            Has("Ctx.clear", "/*returned*/", "exact"),
            Has("Ctx.clear", "/*arrow*/", "exact"),
            Has("Ctx.clear", "/*typed*/", "exact"),
            Has("Ctx.clear", "/*deep*/", "exact"),
            Has("Ctx.clear", "/*element*/", "exact"),
            Has("Ctx.clear", "/*passed*/", "exact"),
            Has("Ctx.clear", "/*result*/", "exact"),
            Has("Ctx.clear", "/*this*/", "exact"),
            Has("Ctx.clear", "/*picked*/", "exact"),
            Has("Ctx.clear", "/*brand*/", "exact"),
            Has("Ctx.clear", "/*prop*/", "exact"),
            Has("Ctx.clear", "/*part*/", "exact"),
            Has("Ctx.clear", "/*each*/", "exact"),
            Has("Ctx.clear", "/*view*/", "exact"),
            Has("Store.clear", "/*renamed*/", "exact"),
            Has("Store.clear", "/*store*/", "exact"),
            Not("Store.clear", "/*picked*/", ""),
            Not("Ctx.clear", "/*literal*/", ""),
            Not("Ctx.clear", "/*map*/", ""),
        ],
    },
    // Constants and statics of this and another file, `enumerate()`, a match that gives what its
    // pattern binds, `**self`, a primitive's path.
    Case {
        lang: "rust-constants",
        files: &[
            (
                "src/lib.rs",
                r#"pub mod defs;
use crate::defs::{FLAGS, ONE};
pub trait Flag { fn name(&self) -> &'static str; }
pub struct Bin;
impl Flag for Bin { fn name(&self) -> &'static str { "" } }
pub struct Other;
impl Other { pub fn name(&self) {} }
impl From<u8> for Other { fn from(b: u8) -> Other { Other } }
pub struct Held { pub flag: Bin }
pub enum Look<'a> { Match(&'a Held), Bad(u8) }
pub fn look() -> Look<'static> { loop {} }
pub fn run() {
    for flag in FLAGS.iter() { flag.name(); /*each*/ }
    for (i, flag) in FLAGS.iter().enumerate() { flag.name(); /*pair*/ }
    FLAGS.iter().enumerate().for_each(|(i, f)| { f.name(); /*closure*/ });
    ONE.name(); /*static*/
    crate::defs::ONE.name(); /*path*/
    let held = match look() { Look::Match(m) => m, Look::Bad(_) => return };
    held.flag.name(); /*arm*/
    let c = char::from(1); /*primitive*/
}
impl<'a, S: Flag + ?Sized> Flag for &'a mut S {
    fn name(&self) -> &'static str { (**self).name() /*derefs*/ }
}
"#,
            ),
            (
                "src/defs.rs",
                r#"use crate::{Bin, Flag};
pub const FLAGS: &[&dyn Flag] = &[&Bin];
pub static ONE: Bin = Bin;
"#,
            ),
        ],
        checks: &[
            Has("Bin.name", "/*each*/", "hierarchy"),
            Has("Bin.name", "/*pair*/", "hierarchy"),
            Has("Bin.name", "/*closure*/", "hierarchy"),
            Has("Bin.name", "/*static*/", "exact"),
            Has("Bin.name", "/*path*/", "exact"),
            Has("Bin.name", "/*arm*/", "exact"),
            Not("Other.name", "/*each*/", ""),
            Not("Other.name", "/*derefs*/", ""),
            Not("Other.from", "/*primitive*/", ""),
        ],
    },
    // A generic function's parameters: its type parameters share their field in the grammar.
    Case {
        lang: "dart-generic-params",
        files: &[(
            "lib/a.dart",
            r#"class Two { void go() {} void call(int a) {} }
class Six { void go() {} }
void plain<T>(Two t) { t.go(); /*positional*/ }
void named<T>({required Two t}) { t.go(); /*named*/ }
class Box { void put<T>(Six s, Two t) { s.go(); /*six*/ t.go(); /*method*/ } }
void fun<R>({R Function(int index)? f}) { f?.call(1); /*function*/ }
"#,
        )],
        checks: &[
            Has("Two.go", "/*positional*/", "exact"),
            Has("Two.go", "/*named*/", "exact"),
            Has("Two.go", "/*method*/", "exact"),
            Has("Six.go", "/*six*/", "exact"),
            Not("Six.go", "/*positional*/", ""),
            Not("Two.call", "/*function*/", ""),
        ],
    },
    // One name, constants of two types: only the file's own is sure.
    Case {
        lang: "rust-constant-twins",
        files: &[
            (
                "src/lib.rs",
                r#"pub mod defs; pub mod a; pub mod c; pub mod d;
pub struct Bin; impl Bin { pub fn name(&self) {} }
pub struct Other; impl Other { pub fn name(&self) {} }
pub static ONE: Bin = Bin;
pub fn go() { ONE.name(); /*own*/ }
pub fn path() { crate::defs::ONE.name(); /*path*/ }
pub fn arm(m: Other) {
    let h = match ext::e() { Ok(m) => { m } Err(_) => return };
    h.name(); /*arm*/
}
"#,
            ),
            (
                "src/defs.rs",
                "use crate::Other;\npub static ONE: Other = Other;\n",
            ),
            (
                "src/d.rs",
                "use crate::defs::ONE;\npub fn go() { ONE.name(); /*import*/ }\n",
            ),
        ],
        checks: &[
            Has("Bin.name", "/*own*/", "exact"),
            Not("Bin.name", "/*path*/", ""),
            Not("Bin.name", "/*import*/", ""),
            Out("Bin.name", "3 on a receiver of unknown type"),
            Not("Other.name", "/*own*/", ""),
            Not("Other.name", "/*arm*/", ""),
            Out("Other.name", "3 on a receiver of unknown type"),
        ],
    },
    // A call that leaves an optional parameter out may still be the method's.
    Case {
        lang: "dart-optional-params",
        files: &[(
            "a.dart",
            r#"class A { void nam(int a, {bool b = false}) {} void pos(int a, [int b = 1]) {} }
class B { void nam(int a, {bool b = false}) {} void pos(int a, [int b = 1]) {} }
void u(x) { x.nam(1); x.pos(1); x.pos(); }
"#,
        )],
        checks: &[
            Out("A.nam", "1 on a receiver of unknown type"),
            Out("A.pos", "1 on a receiver of unknown type"),
        ],
    },
    Case {
        lang: "cpp-open-params",
        files: &[(
            "a.cpp",
            r#"struct A { void pack(int a, int b); void none(void); void dots(int a, ...); void def(int a, int b = 1); };
struct B { void pack(int a, int b); void none(void); void dots(int a, ...); void def(int a, int b = 1); };
template <class... T> void u(T... args) {
    auto x = make();
    x.pack(args...);
    x.none();
    x.dots(1, 2, 3);
    x.def(1, 2);
}
"#,
        )],
        checks: &[
            Out("A.pack", "1 on a receiver of unknown type"),
            Out("A.none", "1 on a receiver of unknown type"),
            Out("A.dots", "1 on a receiver of unknown type"),
            Out("A.def", "1 on a receiver of unknown type"),
        ],
    },
    // A function returning a reference is a definition like any other, and its body is read.
    Case {
        lang: "cpp-function-returning-a-reference",
        files: &[(
            "a.cpp",
            r#"int helper(int n);
struct Buf {
    Buf& append(int n);
    Buf& clear() { helper(1); return *this; }
};
Buf& Buf::append(int n) { helper(2); return *this; }
Buf&& moved(Buf& b) { helper(3); return static_cast<Buf&&>(b); }
"#,
        )],
        checks: &[
            Def("Buf.append", "Buf& Buf::append(int n)"),
            Def("Buf.clear", "Buf& clear()"),
            Def("moved", "Buf&& moved(Buf& b)"),
            Has("helper", "helper(1)", "[exact"),
            Has("helper", "helper(2)", "[exact"),
            Has("helper", "helper(3)", "[exact"),
        ],
    },
    // A C header behind an include guard and `extern "C"` lists its macros and its prototypes,
    // also those whose return type is an export macro's argument.
    Case {
        lang: "cpp-c-header-outline",
        files: &[(
            "api.h",
            r#"#ifndef API_H
#define API_H
#ifdef __cplusplus
extern "C" {
#endif
#define API_MAX 16
#define API_PUBLIC(type) type
struct item;
extern int api_count;
int api_open(const char *path);
struct item *api_first(void);
API_PUBLIC(char *) api_print(const struct item *it);
#ifdef __cplusplus
}
#endif
#endif
"#,
        )],
        checks: &[
            Def("API_MAX", "#define API_MAX 16"),
            Def("api_count", "extern int api_count"),
            Def("api_open", "int api_open(const char *path)"),
            Def("api_first", "struct item *api_first(void)"),
            Def("api_print", "API_PUBLIC(char *) api_print("),
            NoOut("api.h", "`API_H`"),
        ],
    },
    // `Outer::Inner::helper` is a method of `Inner`; the same name in `Outer` is another method.
    Case {
        lang: "cpp-nested-class-out-of-line",
        files: &[(
            "a.cpp",
            r#"namespace ns {
struct Outer {
    struct Inner { void helper(); void run(); };
    void helper();
};
}
void ns::Outer::Inner::helper() {}
void ns::Outer::helper() {}
void ns::Outer::Inner::run() { helper(); }
"#,
        )],
        checks: &[
            Def("Inner.helper", "void ns::Outer::Inner::helper()"),
            Def("Outer.helper", "void ns::Outer::helper()"),
            Has("Inner.helper", "helper();", "[exact"),
            Not("Outer.helper", "helper();", ""),
        ],
    },
    // The element of a container and the value of a smart pointer keep the type written in the
    // template's arguments, also when the template itself is not in the repository.
    Case {
        lang: "cpp-receiver-through-a-template",
        files: &[(
            "a.cpp",
            r#"#include <map>
#include <vector>
struct Db { void save(int n); };
struct Other { void save(int n); };
void f(std::vector<Db>& v, std::map<int, Db>& m, std::vector<Other>& w) {
    v.front().save(1);
    auto it = m.find(1);
    it->second.save(2);
    auto p = QSharedPointer<Db>::create();
    p->save(3);
    w.back().save(4);
}
"#,
        )],
        checks: &[
            Has("Db.save", "v.front().save(1)", "[exact"),
            Has("Db.save", "it->second.save(2)", "[exact"),
            Has("Db.save", "p->save(3)", "[exact"),
            Not("Db.save", "w.back().save(4)", ""),
            Has("Other.save", "w.back().save(4)", "[exact"),
        ],
    },
    // `Type.Type` lists each way an object of the type is made.
    Case {
        lang: "cpp-constructor-uses",
        files: &[(
            "a.cpp",
            r#"#include <memory>
struct User { User(int id); };
struct Admin : User { Admin() : User(1) {} };
int id;
void f() {
    User a(2);
    User b{3};
    User c(id);
    auto d = new User(4);
    auto e = std::make_unique<User>(5);
    auto g = User(6);
}
"#,
        )],
        checks: &[
            Has("User.User", "Admin() : User(1)", "[exact"),
            Has("User.User", "User a(2)", "[exact"),
            Has("User.User", "User b{3}", "[exact"),
            Has("User.User", "User c(id)", "[exact"),
            Has("User.User", "new User(4)", "[exact"),
            Has("User.User", "make_unique<User>(5)", "[exact"),
            Has("User.User", "User(6)", "[exact"),
        ],
    },
    // A function that is stored or passed is used there, under a label that says reference.
    Case {
        lang: "cpp-function-as-a-value",
        files: &[
            (
                "cmd.c",
                r#"struct cmd { const char *name; int (*exec)(int); };
static int cmd_kill_exec(int n) { return n; }
static void on_free(void *p) {}
const struct cmd table[] = { { "kill", cmd_kill_exec }, { .name = "k", .exec = cmd_kill_exec } };
void set(void (*cb)(void *));
void init(void) { set(on_free); set(&on_free); }
void shadow(void (*on_free)(void *)) { set(on_free); }
int (*pick(int k))(int) { return k ? cmd_kill_exec : 0; }
"#,
            ),
            (
                "other.c",
                "static void (*on_free)(void *);\nvoid other(void) { reset(on_free); }\n",
            ),
            (
                "w.cpp",
                r#"struct Widget { void onClick(); void init(); int on_free; };
void Widget::init() { connect(this, &Widget::onClick); keep(on_free); }
"#,
            ),
        ],
        checks: &[
            Has(
                "cmd_kill_exec",
                "{ \"kill\", cmd_kill_exec }",
                "function ref",
            ),
            Has("on_free", "set(on_free); set(&on_free)", "function ref"),
            Has(
                "cmd_kill_exec",
                "return k ? cmd_kill_exec : 0",
                "function ref",
            ),
            Not("on_free", "void shadow(", ""),
            Not("on_free", "reset(on_free)", ""),
            Not("on_free", "keep(on_free)", ""),
            Has("Widget.onClick", "&Widget::onClick", "method ref"),
        ],
    },
    // A macro may take a type's or a field's name; a file-scope lambda's parameter and a local
    // enumerator are nearer than the function.
    Case {
        lang: "cpp-name-that-is-no-function",
        files: &[
            (
                "n.c",
                r#"#define HEAD(name, type) struct name { struct type *root; }
#define FIELD(type, member) __builtin_offsetof(struct type, member)
#define with_cb(f) set(f)
struct item { int next; };
struct item *item(int k) { return 0; }
int next(int x) { return x; }
void set(int (*f)(int));
HEAD(tree, item);
int off(void) { return FIELD(item, next); }
void lower(void) { with_cb(next); }
void plain(void) { set(next); }
"#,
            ),
            (
                "g.cpp",
                r#"int limit(int x) { return x; }
int apply(int x);
int pass(int (*f)(int));
auto glob = [](int limit) { return apply(limit); };
auto inner = [] { int limit = 2; return apply(limit); };
int local() { enum E { limit = 3 }; return apply(limit + 0) + apply(limit); }
int scoped() { enum class S { limit }; return pass(limit); }
auto uses = [](int n) { return pass(limit); };
"#,
            ),
            (
                "e.c",
                "enum level { low, limit };\nint apply(int x);\nint lv(void) { return apply(limit); }\n",
            ),
        ],
        checks: &[
            Not("item", "HEAD(tree, item)", ""),
            Has("next", "FIELD(item, next)", "probable: function ref"),
            Has("next", "with_cb(next)", "probable: function ref"),
            Has("next", "{ set(next); }", "exact: function ref"),
            Not("limit", "auto glob", ""),
            Not("limit", "int lv(void)", ""),
            Not("limit", "auto inner", ""),
            Not("limit", "int local()", ""),
            Has("limit", "int scoped()", "exact: function ref"),
            Has("limit", "auto uses", "exact: function ref"),
        ],
    },
    // What a neighbour of each rule above must not do: a repository type's own `second`, a
    // template returned with other arguments, a pointer, a loop macro, a nearer name.
    Case {
        lang: "cpp-near-misses-of-templates-and-references",
        files: &[
            (
                "t.cpp",
                r#"struct Db { void clear(); void save(int n); };
struct Span { std::string second; void clear(); };
template <class T> struct Box { Box<std::string> other(); Box<T> same(); T* operator->(); };
struct Usb { static Usb* one; Usb* get(); };
Usb* Usb::one(NULL_PTR);
Usb* Usb::get() { return one; }
struct Base { void foo(); };
struct D : Base { Db* operator->(); void k(); };
void D::k() { this->foo(); }
void f(Span s, Box<Db> b, D* d) {
    s.second.clear();
    b.other()->clear();
    b.same()->save(1);
    d->foo();
}
void g(Db& o) {
    Db *p{nullptr};
    Db &r{o};
    Db made{};
    FOREACH_ITEM(k) lost(k);
}
int lost(int n) { return n; }
"#,
            ),
            (
                "w.cpp",
                r#"namespace Ui { class Widget; }
namespace app { struct Tool { Tool(int); }; }
struct Widget { static void onTimer(); void init(); Widget(); };
Widget::Widget() : ui(new Ui::Widget()) {}
auto made = new Widget();
auto tool = new app::Tool(1);
void onTimer();
int size();
void Widget::init() {
    reg(onTimer);
    auto l = [size = 3] { keep(size + 0, size); };
}
template <int size> void a() { use(size); }
void d(int size = 0) { use2(size); }
void e() { use3(size); }
"#,
            ),
        ],
        checks: &[
            Not("Span.clear", "s.second.clear()", ""),
            Not("Db.clear", "b.other()->clear()", ""),
            Has("Db.save", "b.same()->save(1)", ""),
            Not("Widget.Widget", "new Ui::Widget()", ""),
            Has("Widget.Widget", "made = new Widget()", "[exact"),
            Has("Tool.Tool", "new app::Tool(1)", "[exact"),
            Has("Usb.one", "return one;", "[exact"),
            Has("Base.foo", "this->foo()", "[exact"),
            Has("Base.foo", "d->foo()", "[exact"),
            Not("Db.Db", "Db *p{nullptr}", ""),
            Not("Db.Db", "Db &r{o}", ""),
            Has("lost", "lost(k)", "[exact"),
            Has("Widget.onTimer", "reg(onTimer)", "method ref"),
            Not("size", "keep(", ""),
            Not("size", "use(size)", ""),
            Not("size", "use2(size)", ""),
            Has("size", "use3(size)", "function ref"),
        ],
    },
    // A receiver whose syntax says its type: a JSX value, an operator's result, the runtime's
    // `fetch`, a library error's message. Only `any` stays unknown.
    Case {
        lang: "ts-receivers-typed-by-syntax",
        files: &[(
            "a.tsx",
            r#"export class Repo { toString(): string { return 'r' } }
let counter = 0
export function jsxVar() { const t = <div>x</div>; return t.toString() }
export function jsxParen() { return (<p>y</p>).toString() }
export function update() { return (counter++).toString() }
export function plus(a: number, b: number) { return (a + b).toString() }
export function times(a: number, b: number) { return (a * b).toString() }
export function not(a: number) { return (!a).toString() }
export function message(e: unknown) { return (e as Error).message.toString() }
export async function fetched() { return (await fetch('u')).toString() }
export function any(x: any) { return x.toString() }
"#,
        )],
        checks: &[Out(
            "Repo.toString",
            "(filtered 9 other 'toString' call(s), 1 on a receiver of unknown type",
        )],
    },
    // A JSX value is of the `JSX.Element` the repository's own JSX library exports.
    Case {
        lang: "ts-jsx-element-of-the-repository",
        files: &[
            (
                "rt.ts",
                "export class El { render(): string { return '' } }\nexport namespace JSX { export type Element = El }\n",
            ),
            (
                "a.tsx",
                r#"export function a() { const t = <div>x</div>; return t.render() /*var*/ }
export function b() { return (<p>y</p>).render() /*paren*/ }
function C() { return <b/> }
export function c() { return C().render() /*component*/ }
"#,
            ),
        ],
        checks: &[
            Has("El.render", "/*var*/", "exact"),
            Has("El.render", "/*paren*/", "exact"),
            Has("El.render", "/*component*/", "exact"),
            NoOut("El.render", "receiver of unknown type"),
        ],
    },
    // Typing by syntax never hides a call: a later assignment, an imported `fetch`, the
    // repository's own `interface Response`.
    Case {
        lang: "ts-typed-by-syntax-reassigned",
        files: &[(
            "a.jsx",
            "export class Repo { save() {} }\nexport function f() { let v = <p/>; v = new Repo(); v.save() /*reassigned*/ }\n",
        )],
        checks: &[Has("Repo.save", "/*reassigned*/", "exact")],
    },
    Case {
        lang: "ts-fetch-imported",
        files: &[
            ("r.ts", "export class Repo { save(): void {} }\n"),
            (
                "net.ts",
                "declare function wrap(x: any): any\nexport const fetch = wrap(1)\n",
            ),
            (
                "b.ts",
                "import { fetch } from './net'\nexport async function f() { (await fetch()).save() /*imported*/ }\n",
            ),
        ],
        checks: &[Has(
            "Repo.save",
            "/*imported*/",
            "probable: receiver of unknown type",
        )],
    },
    Case {
        lang: "ts-fetch-response-of-the-repository",
        files: &[
            (
                "g.ts",
                "declare global { interface Response { save(): void } }\nexport {}\n",
            ),
            (
                "c.ts",
                "export async function f() { (await fetch('u')).save() /*aug*/ }\n",
            ),
        ],
        checks: &[Has("Response.save", "/*aug*/", "exact")],
    },
    // Two JSX libraries in one repository: either may be meant.
    Case {
        lang: "ts-jsx-element-of-two-modules",
        files: &[
            (
                "rt1.ts",
                "export class El { render(): void {} }\nexport namespace JSX { export type Element = El }\n",
            ),
            (
                "rt2.ts",
                "export class Other { render(): void {} }\nexport namespace JSX { export type Element = Other }\n",
            ),
            (
                "a.tsx",
                "export function f() { return (<p>y</p>).render() /*two*/ }\n",
            ),
        ],
        checks: &[Has("El.render", "/*two*/", "probable")],
    },
    // `Type.member` on a receiver of unknown type: a row while no unrelated type has the member,
    // else a counted place. An override is no rival; a Rails association is one, and so is a
    // library's own member.
    Case {
        lang: "ruby-sole-type-with-the-member",
        files: &[
            (
                "run.rb",
                "def run(s)\n  s.bump_score(1) # r-only\n  s.shown_at # r-attr\n  s.shared_one # r-shared\n  s.stories # r-macro\n  s.close # r-library\nend\ndef typed\n  Story.new.bump_score(2) # r-typed\nend\n",
            ),
            (
                "story.rb",
                "class Story\n  attr_accessor :shown_at\n  def bump_score(n) = n\n  def shared_one = 1\n  def close = 1\nend\nclass Feature < Story\n  def bump_score(n) = n + 1\nend\nclass Rival\n  def shared_one = 2\nend\nclass Domain\n  def stories = []\nend\nclass Tag\n  has_many :stories, through: :taggings\nend\n",
            ),
        ],
        checks: &[
            Has("Story.bump_score", "# r-typed", "exact: Story"),
            Has(
                "Story.bump_score",
                "# r-only",
                "probable: receiver of unknown type, no other type defines the name",
            ),
            NoOut("Story.bump_score", "on a receiver of unknown type"),
            Has(
                "Story.shown_at",
                "# r-attr",
                "probable: receiver of unknown type, no other type defines the name",
            ),
            Not("Story.shared_one", "# r-shared", ""),
            Out("Story.shared_one", "1 on a receiver of unknown type"),
            Def("Tag.stories", "has_many :stories"),
            Not("Domain.stories", "# r-macro", ""),
            Out("Domain.stories", "1 on a receiver of unknown type"),
            Not("Story.close", "# r-library", ""),
            Out("Story.close", "1 on a receiver of unknown type"),
        ],
    },
    Case {
        lang: "csharp-sole-type-with-the-member",
        files: &[(
            "a.cs",
            "public class Story {\n  public int ShownAt;\n  public virtual void BumpScore(int n) {}\n  public void SharedOne() {}\n}\npublic class Feature : Story {\n  public override void BumpScore(int n) {}\n}\npublic class Rival { public void SharedOne() {} }\nclass R {\n  void Run(Story t) {\n    var s = Ext.Make();\n    s.BumpScore(1); // c-only\n    var x = s.ShownAt; // c-field\n    s.SharedOne(); // c-shared\n    t.BumpScore(2); // c-typed\n  }\n}\n",
        )],
        checks: &[
            Has("Story.BumpScore", "// c-typed", "exact: Story"),
            Has(
                "Story.BumpScore",
                "// c-only",
                "probable: receiver of unknown type, no other type defines the name",
            ),
            Has(
                "Story.ShownAt",
                "// c-field",
                "probable: receiver of unknown type, no other type defines the name",
            ),
            Not("Story.SharedOne", "// c-shared", ""),
            Out("Story.SharedOne", "1 on a receiver of unknown type"),
            // Which overload it means is not known.
            Has("Story.BumpScore(int)", "// c-only", "unresolved receiver"),
        ],
    },
    Case {
        lang: "php-sole-type-with-the-member",
        files: &[(
            "a.php",
            "<?php\nclass Story {\n  public $shownAt;\n  function bumpScore($n) {}\n  function sharedOne() {}\n}\nclass Rival { function sharedOne() {} }\nfunction run($s, Story $t) {\n  $s->bumpScore(1); // p-only\n  $s->shownAt; // p-field\n  $s->sharedOne(); // p-shared\n  $t->bumpScore(2); // p-typed\n}\n",
        )],
        checks: &[
            Has("Story.bumpScore", "// p-typed", "exact: Story"),
            Has(
                "Story.bumpScore",
                "// p-only",
                "probable: receiver of unknown type, no other type defines the name",
            ),
            Has(
                "Story.shownAt",
                "// p-field",
                "probable: receiver of unknown type, no other type defines the name",
            ),
            Not("Story.sharedOne", "// p-shared", ""),
            Out("Story.sharedOne", "1 on a receiver of unknown type"),
        ],
    },
    // Two terms of one name: the places of both languages; a call the bare name lists is not
    // repeated among them.
    Case {
        lang: "unknown-places-of-two-terms",
        files: &[
            (
                "a.ts",
                "export class A { save(): void {} }\nexport function u(x: any) { x.save(); x.save() }\nexport class A2 { save(): void {} }\n",
            ),
            (
                "b.dart",
                "class B { void save() {} }\nclass B2 { void save() {} }\nvoid u(x) {\n  x.save();\n  x.save();\n  x.save();\n}\n",
            ),
        ],
        checks: &[
            Out("A.save B.save", "5 on a receiver of unknown type"),
            // Two calls on line 2: the row says so, as the header's count does.
            Out("A.save B.save", "- a.ts:2 x2\n- b.dart:4, 5, 6\n"),
            NoOut("save A.save", "## Receiver of unknown type"),
        ],
    },
    // Each name of a list is answered as it would be alone, and the ones not found are said.
    Case {
        lang: "a-list-with-a-name-that-is-not-found",
        files: &[
            (
                "m.py",
                "class Order:\n    def total(self): pass\n\ndef price(order: Order) -> int:\n    order.total() # known\n\ndef ship(o) -> Order:\n    return Order() # built\n",
            ),
            (
                "post.rb",
                "class Post\n  def gone?(x) = x\n  def title = 1\n  def save! = 2\n  def show\n    gone?(1) # mark\n    title() # plain\n    save!\n  end\nend\n",
            ),
        ],
        checks: &[
            // A `Type.member` beside a bare name.
            Def("Order.total nosuch", "def total(self)"),
            Has("Order.total nosuch", "# known", "exact: Order"),
            Out("nosuch Order.total", "\n> Note: not found: `nosuch`\n"),
            // Two qualified names.
            Has("Order.total Nope.gone", "# known", "exact: Order"),
            Out(
                "Order.total Nope.gone",
                "\n> Note: not found: `Nope.gone`\n",
            ),
            // Bare names keep the rows and labels of their own: no word score.
            Has(
                "Order price Shipment",
                "price(order: Order)",
                "exact: param",
            ),
            Has("Order price Shipment", "# built", "exact: new"),
            NoOut("Order price Shipment", "probable"),
            Out(
                "Order Shipment price Parcel",
                "\n> Note: not found: `Shipment`, `Parcel`\n",
            ),
            NoOut("Order price", "not found"),
            // No name of the list is there.
            Out(
                "Nope.gone Nada.x",
                "\n> Note: not found: `Nope.gone`, `Nada.x`\n",
            ),
            // Ruby names keep their mark.
            Has("Post.gone? Post.title", "# mark", "exact: Post"),
            Has("Post.gone? Post.title", "# plain", "exact: Post"),
            Def("title gone? save!", "def save!"),
            Has("gone? save! title", "# mark", "exact: Post"),
            Def("Post.save! Post.none?", "def save!"),
            Out("Post.save! Post.none?", "not found: `Post.none?`"),
        ],
    },
    // A signature among names selects its overload; `()` after a name selects none.
    Case {
        lang: "a-list-with-signatures",
        files: &[(
            "A.java",
            "class A {\n    void f(int a) {}\n    void f(String a, int b) {}\n    void g(int a) {}\n}\n",
        )],
        checks: &[
            Out("A.f(String, int) A.g", "2 def(s)"),
            Def("A.f(String, int) A.g", "f(String a, int b)"),
            Out("A.f() A.g()", "3 def(s)"),
            NoOut("A.f() A.g()", "not found"),
        ],
    },
    // The signature beside a filler was found: no "not found", and its types are no names.
    Case {
        lang: "a-signature-beside-a-filler",
        files: &[(
            "k.ts",
            "class Card { open(a: string) { return a; }\n  close() { this.open('x'); /*use*/ }\n}\n",
        )],
        checks: &[
            Def("Card.open(string) find", "open(a: string)"),
            Has("Card.open(string) find", "/*use*/", "exact: Card"),
            Out("Card.open(string) find", "1 def(s), 1 call(s)"),
            NoOut("Card.open(string) find", "not found"),
            NoOut("Card.open(string) and", "not found"),
        ],
    },
    // Two names used or defined on one line: each keeps its row, its label and its place.
    Case {
        lang: "two-names-on-one-line",
        files: &[
            (
                "a.py",
                "class Repo:\n    def persist(self, x): pass\n\nclass Other:\n    def persist(self, x): pass\n\ndef load():\n    return 1\n\ndef one(r):\n    r.persist(load())  # both\n\ndef two(r):\n    r.persist(2)\n",
            ),
            (
                "b.ts",
                "export const lo = 1, hi = 2;\nexport function use() { return hi + lo; /*read*/ }\n",
            ),
        ],
        checks: &[
            Has("persist load", "# both", "unresolved receiver"),
            Has("persist load", "# both", "exact: direct call"),
            Has("load persist", "# both", "unresolved receiver"),
            Has("load persist", "# both", "exact: direct call"),
            // The place of one name stays beside the other's row on that line.
            Out("Repo.persist load", "2 on a receiver of unknown type"),
            Out("Repo.persist load", "- a.py:11, 14\n"),
            Out("load Repo.persist", "- a.py:11, 14\n"),
            NoOut("persist Repo.persist", "## Receiver of unknown type"),
            Def("lo hi", "const lo"),
            Out("lo hi", "2 def(s)"),
            // One label, one row.
            Out("lo hi", "1 call(s)"),
        ],
    },
    // Lower-case names are a list too; a message, a question and one known word are not.
    Case {
        lang: "a-list-of-lower-case-names",
        files: &[
            (
                "a.py",
                "def load(p): return p\n\ndef persist(p): return p\n\ndef run():\n    persist(1)  # save\n    load(2)  # read\n",
            ),
            (
                "m.ts",
                "export const s = 'load failed badly';\nexport const t = 'run persist load';\n",
            ),
        ],
        checks: &[
            Has("load persist nosuch", "# save", "exact: direct call"),
            Has("load persist nosuch", "# read", "exact: direct call"),
            Out("load persist nosuch", "> Note: not found: `nosuch`\n"),
            NoOut("load persist nosuch", "failed badly"),
            Out("run persist load", "## Matches"),
            NoOut("how does load persist run", "not found"),
            NoOut("load persist with nosuch", "not found"),
            Out(
                "load persist run aa bb cc dd",
                "> Note: more than 6 names: scored together",
            ),
        ],
    },
    // A line the answer lists, and a whole-line comment, are no lines left unsaid.
    Case {
        lang: "unclassified-lines-that-are-told-or-comments",
        files: &[
            ("app.yaml", "retries: 3\nother: ${retries}\n"),
            ("r.py", "def retry(cfg):\n    return cfg[\"retries\"]\n"),
            (
                "a.sh",
                "total_up() {\n  echo 1\n}\n# total_up is called below\ntotal_up\n",
            ),
            (
                "p.html",
                "<!-- grand -->\n<p>grand</p>\n<!-- a --> <b>grand</b>\n",
            ),
            ("g.ts", "export function grand() { return 1; }\n"),
        ],
        checks: &[
            Has("retries", "cfg[\"retries\"]", "exact: literal match"),
            NoOut("retries", "unclassified"),
            NoOut("total_up", "unclassified"),
            Out("grand", "2 more line(s) in 1 file(s) mention `grand`"),
        ],
    },
    // Python: a receiver of unknown type may be a `str` or a `dict`.
    Case {
        lang: "python-sole-type-with-a-builtins-method",
        files: &[(
            "a.py",
            "class Repo:\n    def strip(self): pass\n    def rename(self): pass\n\ndef one(session):\n    session.strip()  # maybe-str\n    session.rename()  # sole\n",
        )],
        checks: &[
            Not("Repo.strip", "# maybe-str", ""),
            Out("Repo.strip", "1 on a receiver of unknown type"),
            Has("Repo.rename", "# sole", "no other type defines the name"),
        ],
    },
    // A constraint written over several lines stays on the call's one row.
    Case {
        lang: "go-multi-line-constraint-label",
        files: &[(
            "g.go",
            "package a\n\ntype MyInt int\n\nfunc (m MyInt) Do() {}\n\nfunc P[T interface {\n\tDo()\n}](x T) {\n\tx.Do() /*multi*/\n}\n",
        )],
        checks: &[
            Has("MyInt.Do", "/*multi*/", "hierarchy: interface { Do() }"),
            NoOut("MyInt.Do", "interface {\n"),
        ],
    },
    // A bare name that only a local function or closure bears: its calls are listed (as in
    // 0.4.2); beside a function of the name, the local's call is not that function's.
    Case {
        lang: "local-function-of-an-undeclared-name",
        files: &[
            (
                "a.dart",
                "void main() {\n  int helper() => 1;\n  helper(); /*dart*/\n}\n",
            ),
            (
                "a.go",
                "package a\n\nfunc named() int { return 0 }\n\nfunc Main() {\n\tclosure := func() int { return 1 }\n\tclosure() /*go*/\n\tnamed := func() int { return 2 }\n\tnamed() /*shadow*/\n}\n",
            ),
        ],
        checks: &[
            Has("helper", "/*dart*/", "exact"),
            Has("closure", "/*go*/", "exact"),
            Not("named", "/*shadow*/", ""),
        ],
    },
    // C#: the type guessed for an outside generic call proves no miss; a class reaching an
    // interface's member is `hierarchy`.
    Case {
        lang: "csharp-guessed-receivers-and-class-to-interface",
        files: &[(
            "A.cs",
            r#"using Lib;
public interface IB { }
public static class Ext {
    public static IB AddAuthToken(this IB b) => b;
    public static IB AddApi(this IB b, double v) => b;
}
public interface IUow { System.Threading.Tasks.Task<int> SaveChangesAsync(); }
public class Ctx : DbContext, IUow { public async System.Threading.Tasks.Task Commit() { await SaveChangesAsync(); /*self*/ } }
class U {
    Ctx _ctx;
    void M(Services s) {
        s.AddGrpcClient<Foo.Client>(o => o.X = 1).AddAuthToken(); /*generic-arg*/
        s.AddHttpClient<Foo.Client>().AddAuthToken(); /*generic*/
        s.Plain().AddAuthToken(); /*plain*/
        s.AddHttpClient<Foo.Client>().AddApi(2.0).AddAuthToken(); /*via-repo*/
        _ctx.SaveChangesAsync(); /*field*/
    }
}
"#,
        )],
        checks: &[
            Has("Ext.AddAuthToken", "/*generic-arg*/", "unresolved"),
            Has("Ext.AddAuthToken", "/*generic*/", "unresolved"),
            Has("Ext.AddAuthToken", "/*plain*/", "unresolved"),
            Has("Ext.AddAuthToken", "/*via-repo*/", "probable"),
            Has("IUow.SaveChangesAsync", "/*self*/", "hierarchy"),
            Has("IUow.SaveChangesAsync", "/*field*/", "hierarchy"),
        ],
    },
    // `impl<T> Tr for T` gives the outer type `m` before any `Deref` step.
    Case {
        lang: "rust-blanket-before-deref",
        files: &[(
            "src/lib.rs",
            r#"use std::ops::Deref;
pub trait Describe { fn describe(&self) -> u32; }
impl<T> Describe for T { fn describe(&self) -> u32 { 0 } }
pub struct Other;
impl Other { pub fn describe(&self) -> u32 { 9 } }
pub struct Hold(pub Other);
impl Deref for Hold {
    type Target = Other;
    fn deref(&self) -> &Other { &self.0 }
}
pub trait Marker {}
pub trait Named { fn name(&self) -> u32; }
impl<T: Marker> Named for T { fn name(&self) -> u32 { 0 } }
pub struct Inner;
impl Inner { pub fn name(&self) -> u32 { 1 } }
pub struct Wrap(pub Inner);
impl Deref for Wrap {
    type Target = Inner;
    fn deref(&self) -> &Inner { &self.0 }
}
pub fn handle(hold: Hold) {
    hold.describe(); // h-blanket
}
pub fn bounded(wrap: Wrap) {
    wrap.name(); // h-bounded
}
"#,
        )],
        checks: &[
            Not("Hold.deref", "h-blanket", ""),
            Not("Other.describe", "h-blanket", ""),
            Has("Describe.describe", "h-blanket", ""),
            Not("Wrap.deref", "h-bounded", "exact"),
            Has("Wrap.deref", "h-bounded", "probable"),
            Not("Inner.name", "h-bounded", "exact"),
            Has("Inner.name", "h-bounded", "probable"),
        ],
    },
    // A bare call of a local cast to a member's type calls the local, not the member.
    Case {
        lang: "ts-local-of-member-type",
        files: &[(
            "a.ts",
            r#"export interface Router<T> { match(method: string, path: string): T }
export function build<T>(this: Router<T>, method: string, path: string): T {
  const match = ((m: string, p: string) => null) as Router<T>['match']
  this.match = match
  return match(method, path) /*local*/
}
export function viaObject<T>(r: Router<T>) { return r.match('GET', '/') /*method*/ }
"#,
        )],
        checks: &[
            Not("Router.match", "/*local*/", "exact"),
            Has("Router.match", "/*local*/", "probable"),
            Has("Router.match", "/*method*/", "exact"),
        ],
    },
    // A handler behind `...middleware: M` in a rest tuple, and one given to a returned function.
    Case {
        lang: "ts-callback-behind-spread",
        files: &[(
            "a.ts",
            r#"export class Ctx<E> { req = new Req() }
export class Req { param(k: string): string { return k } }
export interface Define<E> {
  <E2 = E, M extends unknown[] = []>(...args: [...middleware: M, handler: (c: Ctx<E2>) => void]): void
}
export const define: Define<any> = null as any
export interface Validated<E> {
  <E2 = E>(options: object): <E3 = E2>(handler: (c: Ctx<E3>) => void) => void
}
export const validated: Validated<any> = null as any
export function useIt() {
  define((c) => { c.req.param('id') /*spread*/ })
  validated({})((c) => { c.req.param('id') /*curried*/ })
}
"#,
        )],
        checks: &[
            Has("Req.param", "/*spread*/", "exact"),
            Has("Req.param", "/*curried*/", "exact"),
            NoOut("Req.param", "receiver of unknown type"),
        ],
    },
    // A spread of a fixed-length tuple keeps its places.
    Case {
        lang: "ts-tuple-alias-spread",
        files: &[(
            "a.ts",
            r#"export class Req { body(): void {} } export class Ctx { body(): void {} }
type Base = [req: Req, id: number];
type Handler = (...args: [...Base, ctx: Ctx]) => void;
export const h: Handler = (r, id, ctx) => {
  r.body() /*req*/;
  ctx.body() /*ctx*/
}
"#,
        )],
        checks: &[
            Has("Req.body", "/*req*/", "exact"),
            Has("Ctx.body", "/*ctx*/", "exact"),
            Not("Ctx.body", "/*req*/", ""),
        ],
    },
    // A value written with a member's type may be the member.
    Case {
        lang: "ts-value-of-member-type",
        files: &[(
            "a.ts",
            r#"export class Repo { save(): void {} }
export function a(o: Repo) { const save: Repo['save'] = o.save.bind(o); save() /*bound*/ }
export function b(o: Repo) { const save = o.save as Repo['save']; save() /*cast*/ }
export function c(save: Repo['save']) { save() /*param*/ }
"#,
        )],
        checks: &[
            Has("Repo.save", "/*bound*/", "probable"),
            Has("Repo.save", "/*cast*/", "probable"),
            Has("Repo.save", "/*param*/", "probable"),
        ],
    },
    // A shadowing parameter or local of a top-level variable's name is not that variable.
    Case {
        lang: "go-shadowed-variable",
        files: &[(
            "a.go",
            r#"package a

import "time"

var clock = time.Now

func Param(clock func() time.Time) {
	clock() /*param*/
}

func Use() {
	clock() /*global*/
}
"#,
        )],
        checks: &[
            Has("clock", "/*global*/", "exact"),
            Not("clock", "/*param*/", ""),
        ],
    },
    // A package-qualified name is that package's function or type alone.
    Case {
        lang: "go-package-qualified",
        files: &[
            ("go.mod", "module ex.com/q\n"),
            (
                "store/store.go",
                r#"package store

type Store struct{ n int }

func New() *Store { return &Store{} }
"#,
            ),
            (
                "api/api.go",
                r#"package api

type Store struct{ s string }

func New() *Store { return &Store{} }

func local() { New() /*api*/ }
"#,
            ),
            (
                "main.go",
                r#"package main

import (
	"ex.com/q/api"
	"ex.com/q/store"
)

type maker interface{ New() maker }

type opener func(path string) (*store.Store /*signature*/, error)

type deps struct{ s any }

func zero[T any]() {}

func wire(d *deps, p *store.Store) {
	d.s = new(store.Store) /*allocated*/
	run(
		(*store.Store)(p), /*converted*/
		new(api.Store),    /*foreign*/
	)
	zero[store.Store]() /*argument*/
	_ = d.s.(*store.Store) /*asserted*/
	_ = struct{ s *store.Store /*unnamed*/ }{}
}

func run(s *store.Store /*param*/, a *api.Store) {}

func unknown(m interface{ Get() maker }) {
	m.Get().New() /*value*/
}

func main() {
	run(
		store.New(), /*store*/
		api.New(), /*other*/
	)
}
"#,
            ),
        ],
        checks: &[
            Def("store.New", "store/store.go"),
            Has("store.New", "/*store*/", "exact"),
            Not("store.New", "/*other*/", ""),
            Not("store.New", "/*api*/", ""),
            Not("store.New", "/*value*/", ""),
            Has("api.New", "/*api*/", "exact"),
            Def("store.Store", "type Store"),
            Has("store.Store", "/*param*/", "exact: param"),
            Has("store.Store", "/*signature*/", "exact: func type"),
            Has("store.Store", "/*allocated*/", "exact: new"),
            Has("store.Store", "/*converted*/", "exact: new"),
            Has("store.Store", "/*argument*/", "exact: type argument"),
            Has("store.Store", "/*asserted*/", "exact: type assertion"),
            Has("store.Store", "/*unnamed*/", "exact: field"),
            Not("store.Store", "/*foreign*/", ""),
            Not("store.Store", "api/api.go", ""),
        ],
    },
    // `package store_test` in the same directory is another package.
    Case {
        lang: "go-external-test-package",
        files: &[
            ("go.mod", "module ex.com/m\n"),
            (
                "store/store.go",
                "package store\n\nfunc New() int { return 1 }\n\nfunc own() { New() /*own*/ }\n",
            ),
            (
                "store/in_test.go",
                "package store\n\nfunc in() { New() /*inside*/ }\n",
            ),
            (
                "store/s_test.go",
                r#"package store_test

import "ex.com/m/store"

func New() int { return 2 }

func run() {
	New()       /*bare*/
	store.New() /*qualified*/
}
"#,
            ),
        ],
        checks: &[
            Has("store.New", "/*own*/", "exact"),
            Has("store.New", "/*inside*/", "exact"),
            Has("store.New", "/*qualified*/", "exact"),
            Not("store.New", "/*bare*/", ""),
            NoOut("store.New", "return 2"),
            Def("store_test.New", "store/s_test.go"),
            Has("store_test.New", "/*bare*/", "exact"),
            Not("store_test.New", "/*own*/", ""),
            NoOut("store_test.New", "return 1"),
        ],
    },
    // `T{Name: v}` writes the field, also where the literal's type is left out.
    Case {
        lang: "go-literal-key",
        files: &[(
            "a.go",
            r#"package a

type Limits struct{ Max int }

type Config struct {
	Addr   string
	Limits Limits
}

type Other struct{ Addr string }

func one() Config {
	return Config{
		Addr:   "a", /*literal*/
		Limits: Limits{Max: 1}, /*nested*/
	}
}

func many() ([]Config, map[string]*Config, []Other) {
	return []Config{
			{Addr: "b"}, /*slice*/
		}, map[string]*Config{
			"x": {Addr: "c"}, /*map*/
		}, []Other{
			{Addr: "d"}, /*other*/
		}
}

func plain() map[string]int {
	const Addr = "k"
	return map[string]int{
		Addr: 1, /*key*/
	}
}
"#,
        )],
        checks: &[
            Has("Config.Addr", "/*literal*/", "exact"),
            Has("Config.Addr", "/*slice*/", "exact"),
            Has("Config.Addr", "/*map*/", "exact"),
            Not("Config.Addr", "/*other*/", ""),
            Not("Config.Addr", "/*key*/", ""),
            Has("Limits.Max", "/*nested*/", "exact"),
        ],
    },
    // A function set, returned or sent is a reference to it; a variable read so is a read.
    Case {
        lang: "go-function-value",
        files: &[(
            "a.go",
            r#"package a

type Fn func()

type Cmd struct{ Run Fn }

func handle() {}

var level = 3

func pick() Fn {
	return handle /*return*/
}

func use(ch chan Fn) int {
	c := Cmd{
		Run: handle, /*field*/
	}
	c.Run = handle  /*assign*/
	var g Fn = handle /*var*/
	ch <- handle    /*send*/
	g()
	c.Run()
	return level /*read*/
}

func hidden(handle Fn) Fn {
	return handle /*param*/
}

func bound(fs []Fn) Fn {
	for _, handle := range fs {
		return handle /*range*/
	}
	return nil
}
"#,
        )],
        checks: &[
            Has("handle", "/*return*/", "exact: function ref"),
            Has("handle", "/*field*/", "exact: function ref"),
            Has("handle", "/*assign*/", "exact: function ref"),
            Has("handle", "/*var*/", "exact: function ref"),
            Has("handle", "/*send*/", "exact: function ref"),
            Not("handle", "/*param*/", ""),
            Not("handle", "/*range*/", ""),
            Has("level", "/*read*/", "exact: read"),
        ],
    },
    // A bare name in a literal or a short declaration; a name something nearer binds is not it.
    Case {
        lang: "go-function-value-in-a-literal",
        files: &[(
            "a.go",
            r#"package a

type Fn func(int) int

type Route struct {
	Path string
	Fn   Fn
}

type T struct{}

func handle(x int) int { return x }

func apply(f Fn) int { return f(1) }

func use(t T) {}

var table = map[string]Fn{"a": handle} /*map*/
var slice = []Fn{handle}               /*slice*/
var routes = []Route{{"r", handle}}    /*unkeyed*/

var g = func(handle Fn) int { return apply(handle) } /*package literal*/
var h = func() Fn {
	handle := slice[0]
	return handle /*local of a package literal*/
}

func run() {
	f := handle /*short*/
	f(1)
}

func (handle T) own() {
	use(handle) /*receiver*/
}

func hidden(handle Fn) []Fn {
	x := handle /*param short*/
	x(1)
	return []Fn{handle} /*param slice*/
}
"#,
        )],
        checks: &[
            Has("handle", "/*map*/", "exact: function ref"),
            Has("handle", "/*slice*/", "exact: function ref"),
            Has("handle", "/*unkeyed*/", "exact: function ref"),
            Has("handle", "/*short*/", "exact: function ref"),
            Not("handle", "/*package literal*/", ""),
            Not("handle", "/*local of a package literal*/", ""),
            Not("handle", "/*receiver*/", ""),
            Not("handle", "/*param short*/", ""),
            Not("handle", "/*param slice*/", ""),
        ],
    },
    // What satisfies an interface is listed at it, by its whole method set and its signatures.
    Case {
        lang: "go-implementers",
        files: &[
            ("go.mod", "module ex.com/i\n"),
            (
                "port/port.go",
                r#"package port

import "io"

type Item struct{}

type Store interface {
	Find(id int) (item Item, err error)
	Save(items ...Item) error
}

type Stream interface {
	io.Closer
	Next() bool
}

type sealed interface{ mark() }

type own struct{} /*own*/

func (own) mark() {}
"#,
            ),
            (
                "pg/pg.go",
                r#"package pg

import "ex.com/i/port"

type DB struct{} /*DB*/

func (*DB) Find(key int) (port.Item, error) { return port.Item{}, nil } /*DB.Find*/
func (*DB) Save(_ ...port.Item) error       { return nil }

type Cached struct{ *DB } /*Cached*/

func (c Cached) Find(id int) (port.Item, error) { return c.DB.Find(id) } /*Cached.Find*/

type Audit struct{} /*Audit*/

func (Audit) Find(q string) (port.Item, error) { return port.Item{}, nil } /*Audit.Find*/
func (Audit) Save(_ ...port.Item) error        { return nil }

type Item struct{}

type Twin struct{} /*Twin*/

func (Twin) Find(id int) (Item, error) { return Item{}, nil }
func (Twin) Save(_ ...Item) error      { return nil }

type Half struct{} /*Half*/

func (Half) Save(_ ...port.Item) error { return nil }

type File struct{} /*File*/

func (File) Close() error { return nil }
func (File) Next() bool   { return false }

func (File) mark() {}
"#,
            ),
        ],
        checks: &[
            Has("Store", "/*DB*/", "exact: implements"),
            Has("Store", "/*Cached*/", "exact: implements"),
            Not("Store", "/*Audit*/", ""),
            Not("Store", "/*Twin*/", ""),
            Not("Store", "/*Half*/", ""),
            Def("Store.Find", "[DB]"),
            Def("Store.Find", "[Cached]"),
            // `io.Closer` is not read: unsure.
            Has("Stream", "/*File*/", "probable: may implement"),
            Has("sealed", "/*own*/", "exact: implements"),
            Not("sealed", "/*File*/", ""),
        ],
    },
    // A method two embedded types give at one depth, or one a field hides, is not in the method set.
    Case {
        lang: "go-implementers-refused",
        files: &[(
            "p.go",
            r#"package p

type Doer interface {
	Do() error
	Undo() error
}

type A struct{}

func (A) Do() error { return nil }

type B struct{}

func (B) Do() error { return nil }

type Amb struct { /*Amb*/
	A
	B
}

func (Amb) Undo() error { return nil }

type Hides struct { /*Hides*/
	A
	Do int
}

func (Hides) Undo() error { return nil }

type Near struct { /*Near*/
	A
	Amb
}

func (Near) Undo() error { return nil }

type Own struct{ Amb } /*Own*/

func (Own) Do() error { return nil }
"#,
        )],
        checks: &[
            Not("Doer", "/*Amb*/", ""),
            Not("Doer", "/*Hides*/", ""),
            Has("Doer", "/*Near*/", "exact: implements"),
            Has("Doer", "/*Own*/", "exact: implements"),
        ],
    },
    // `type A = B` is a type of its own name; its members are `B`'s.
    Case {
        lang: "go-type-alias",
        files: &[(
            "a.go",
            r#"package a

type Payload[T any] struct{ Msg T }

func (p Payload[T]) Send() {}

type Route = Payload[int]

type ID = string

func patch(p Route) { /*alias*/
	p.Send() /*send*/
}

func raw(p Payload[string]) {} /*target*/

func conv(b []byte) string {
	return string(b) /*string*/
}

func lookup(id ID) {} /*id*/
"#,
        )],
        checks: &[
            Def("Route", "type Route = Payload[int]"),
            Has("Route", "/*alias*/", "exact: param"),
            Not("Route", "/*target*/", ""),
            Def("Route.Send", "func (p Payload[T]) Send()"),
            Has("Route.Send", "/*send*/", "exact"),
            Def("ID", "type ID = string"),
            Has("ID", "/*id*/", "exact: param"),
            Not("ID", "/*string*/", ""),
        ],
    },
    // A variable named like a type is not the type, nor is a name in another package.
    Case {
        lang: "go-local-named-like-type",
        files: &[
            ("go.mod", "module ex.com/x\n"),
            ("mem/mem.go", "package mem\n\ntype Mem struct{}\n"),
            (
                "a.go",
                r#"package a

type conn struct{}

func (conn) Close() {}

type pool struct{ conn func() }

func (p *pool) get() {}

func open() (int, *pool) { return 0, nil }

func use(p *pool, all []*pool) {
	conn.Close(conn{}) /*type*/
	p.conn() /*member*/
	for _, conn := range all {
		conn.get() /*range*/
	}
	_, conn := open()
	conn.get() /*local*/
}

func param(conn *pool) {
	conn.get() /*param*/
}
"#,
            ),
            (
                "b/b.go",
                r#"package b

import "ex.com/x/mem"

type P struct{}

func (P) Get() {}

func use(p *P) {
	conn := *p
	conn.Get() /*elsewhere*/
	_ = mem.Mem{} /*literal*/
}
"#,
            ),
        ],
        checks: &[
            Has("conn", "/*type*/", "exact"),
            Not("conn", "/*member*/", ""),
            Not("conn", "/*range*/", ""),
            Not("conn", "/*local*/", ""),
            Not("conn", "/*param*/", ""),
            Not("conn", "/*elsewhere*/", ""),
            Has("Mem", "/*literal*/", "exact: new"),
        ],
    },
    // A nested module may repeat a package's import path: each file means its own module's.
    Case {
        lang: "go-nested-module",
        files: &[
            ("go.mod", "module ex.com/m\n"),
            (
                "filter/filter.go",
                "package filter\n\nfunc New() int { return 1 }\n",
            ),
            (
                "main.go",
                r#"package main

import "ex.com/m/filter"

func main() {
	filter.New() /*root*/
}
"#,
            ),
            ("e2e/go.mod", "module ex.com/m\n"),
            (
                "e2e/filter/filter.go",
                "package filter\n\nfunc Other() int { return 1 }\n",
            ),
        ],
        checks: &[
            Has("New", "/*root*/", "exact"),
            Has("filter.New", "/*root*/", "exact"),
        ],
    },
    Case {
        lang: "rust-shadowed-static",
        files: &[(
            "a.rs",
            r#"fn f() -> i32 { 1 }
static tick: fn() -> i32 = f;
pub fn param(tick: fn() -> i32) {
    tick(); /*param*/
}
pub fn using() {
    tick(); /*global*/
}
"#,
        )],
        checks: &[
            Has("tick", "/*global*/", "exact"),
            Not("tick", "/*param*/", ""),
        ],
    },
    Case {
        lang: "dart-shadowed-variable",
        files: &[(
            "a.dart",
            r#"int f() => 1;
final int Function() ticker = f;
void param(int Function() ticker) {
  ticker(); /*param*/
}
void local() {
  int ticker() => 2;
  ticker(); /*local*/
}
void use() {
  ticker(); /*global*/
}
"#,
        )],
        checks: &[
            Has("ticker", "/*global*/", "exact"),
            Not("ticker", "/*param*/", ""),
            Not("ticker", "/*local*/", ""),
        ],
    },
    // `context.read<T>()` is a `T`; an untyped `read` and `dynamic` name no type.
    Case {
        lang: "dart-provider-lookup",
        files: &[(
            "a.dart",
            r#"import 'package:provider/provider.dart';
class LCounter { void lup() {} }
class LTimer { void lup() {} }
void l1(BuildContext context) => context.read<LCounter>().lup(); // l-read
void l2(BuildContext context) => context.watch<LCounter>().lup(); // l-watch
void l3(BuildContext context) => Provider.of<LCounter>(context).lup(); // l-of
void l4(BuildContext context) { final c = context.read<LCounter>(); c.lup(); } // l-local
void l5(Ref ref) => ref.read(provider).lup(); // l-untyped
void l6(dynamic d) => d.lup(); // l-dynamic
void l8<T extends LCounter>(T t) => t.lup(); // l-bound
dynamic lmake() => LCounter();
void l9() => lmake().lup(); // l-ret
"#,
        )],
        checks: &[
            Has("LCounter.lup", "l-read", "exact: LCounter"),
            Has("LCounter.lup", "l-watch", "exact: LCounter"),
            Has("LCounter.lup", "l-of", "exact: LCounter"),
            Has("LCounter.lup", "l-local", "exact: LCounter"),
            Has("LCounter.lup", "l-bound", "exact: LCounter"),
            Not("LTimer.lup", "l-read", ""),
            Has("lup", "l-untyped", "unresolved"),
            Has("lup", "l-dynamic", "unresolved"),
            Has("lup", "l-ret", "unresolved"),
        ],
    },
    // The repository's own `read<T>()` gives what it declares; one without type parameters does
    // not count against `context.read<T>()`.
    Case {
        lang: "dart-own-lookup",
        files: &[(
            "a.dart",
            r#"class User { void save() {} }
class Order { void save() {} }
class Holder<T> { void save() {}
  static Holder<T> of<T>(Object c) => Holder<T>(); }
class Repo {
  Holder<T> read<T>() => Holder<T>();
  T watch<T>(String k) => throw k;
  Order write() => Order();
}
void a(Repo repo) => repo.read<User>().save(); // w-read
void b(Repo repo) { final h = repo.read<User>(); h.save(); } // w-local
void c() => Holder.of<User>(1).save(); // w-of
void d(Repo repo) => repo.watch<User>('k').save(); // w-param
void e(Repo repo) => repo.write().save(); // w-write
void f(BuildContext c) => ModalRoute.of<User>(c).save(); // w-route
"#,
        )],
        checks: &[
            Has("Holder.save", "// w-read", "exact"),
            Has("Holder.save", "// w-local", "exact"),
            Has("Holder.save", "// w-of", "exact"),
            Has("User.save", "// w-param", "exact"),
            Has("Order.save", "// w-write", ""),
            Not("User.save", "// w-read", ""),
            Not("User.save", "// w-of", ""),
            Not("User.save", "// w-route", "exact"),
        ],
    },
    Case {
        lang: "dart-lookup-beside-plain-read",
        files: &[(
            "a.dart",
            r#"import 'package:provider/provider.dart';
class User { void save() {} }
class Order { void save() {} }
class File2 { Order read() => Order(); }
void a(BuildContext c) => c.read<User>().save(); // p-provider
void b(File2 f) => f.read().save(); // p-own
"#,
        )],
        checks: &[
            Has("User.save", "// p-provider", "exact"),
            Has("Order.save", "// p-own", "exact"),
        ],
    },
    // Typedefs and named extensions are defs.
    Case {
        lang: "dart-typedef-extension-defs",
        files: &[(
            "a.dart",
            r#"typedef TReducer = int Function(int);
extension TIntX on int { int twice() => this * 2; }
int tApply(TReducer f) => f(1).twice(); // t-use
"#,
        )],
        checks: &[
            Def("TReducer", "a.dart:1"),
            Has("TReducer", "t-use", "exact"),
            Def("TIntX", "a.dart:2"),
            Def("TIntX.twice", "a.dart:2"),
            Out("a.dart", "TIntX"),
        ],
    },
    // `const X()` and `new X.named()` construct X.
    Case {
        lang: "dart-const-construction",
        files: &[(
            "a.dart",
            r#"class CDialog { const CDialog(); const CDialog.empty(); }
void cshow(Object o) {}
void c1() { cshow(const CDialog()); } // c-const
void c2() { cshow(const CDialog.empty()); } // c-named
void c3() { cshow(new CDialog()); } // c-new
"#,
        )],
        checks: &[
            Has("CDialog", "c-const", "exact"),
            Has("CDialog", "c-named", "exact"),
            Has("CDialog", "c-new", "exact"),
            Has("CDialog.empty", "c-named", "exact: CDialog"),
            Not("CDialog.empty", "c-const", ""),
        ],
    },
    // A blanket impl of a trait the call's file does not name hides no `Deref` step.
    Case {
        lang: "rust-blanket-out-of-scope",
        files: &[
            (
                "a.rs",
                r#"use std::ops::Deref;
pub struct Inner;
impl Inner { pub fn describe(&self) -> u32 { 9 } }
pub struct Hold(pub Inner);
impl Deref for Hold { type Target = Inner; fn deref(&self) -> &Inner { &self.0 } }
pub fn f(h: Hold) {
    h.describe(); /*call*/
}
"#,
            ),
            (
                "b.rs",
                r#"mod private {
    pub trait Describe { fn describe(&self) -> u32; }
    impl<T> Describe for T { fn describe(&self) -> u32 { 0 } }
}
"#,
            ),
        ],
        checks: &[
            Has("Inner.describe", "/*call*/", "probable"),
            Has("Hold.deref", "/*call*/", "probable"),
        ],
    },
    // A guessed type stays guessed through `?:` and `??`.
    Case {
        lang: "csharp-guess-through-alternatives",
        files: &[(
            "a.cs",
            r#"using Lib;
public class Builder { }
public static class Ext { public static Builder Wire(this Builder b) => b; }
class U {
  void M(Loader l, bool c) {
    var d = c ? l.Make<W>() : l.Make<W>();
    d.Wire(); /*ternary*/
    var e = l.Make<W>() ?? l.Make<W>();
    e.Wire(); /*coalesce*/
    (c ? l.Make<W>() : null).Wire(); /*inline*/
  }
}
"#,
        )],
        checks: &[
            Has("Ext.Wire", "/*ternary*/", "unresolved receiver"),
            Has("Ext.Wire", "/*coalesce*/", "unresolved receiver"),
            Has("Ext.Wire", "/*inline*/", "unresolved receiver"),
        ],
    },
    // A derived Rust member of a type another language declares too.
    Case {
        lang: "rust-derived-beside-java",
        files: &[
            (
                "a.rs",
                r#"#[derive(Clone)]
pub struct Cart;
pub fn f(c: &Cart) -> Cart {
    c.clone() /*rust*/
}
"#,
            ),
            (
                "Cart.java",
                r#"class Cart { public Cart clone() { return this; } }
"#,
            ),
        ],
        checks: &[Has("Cart.clone", "/*rust*/", "exact")],
    },
    // A variant's path is no use of the struct that shares its name.
    Case {
        lang: "rust-variant-named-like-struct",
        files: &[(
            "src/lib.rs",
            r#"pub mod api {
    pub struct Comment { pub body: String }
}
pub mod act {
    pub enum Act { Comment(u32), Gone }
}
use crate::act::Act;
use crate::api::Comment;
pub fn queue(id: u32) -> Act { Act::Comment(id) /*built*/ }
pub fn handle(a: Act) -> u32 {
    match a {
        Act::Comment(id) => id, /*matched*/
        Act::Gone => 0,
    }
}
pub fn sample() -> Comment {
    Comment { body: String::new() } /*struct*/
}
"#,
        )],
        checks: &[
            Has("Comment", "/*struct*/", "exact: new"),
            Not("Comment", "/*built*/", ""),
            Not("Comment", "/*matched*/", ""),
        ],
    },
    // The path or the import says whose function a call means.
    Case {
        lang: "rust-same-named-function-elsewhere",
        files: &[(
            "src/lib.rs",
            r#"use std::io::{self, Write};
pub mod wtr {
    pub struct Out;
    pub fn stdout() -> Out { Out }
}
pub fn a() {
    io::stdout().flush().ok(); /*import*/
    std::io::stdout().flush().ok(); /*path*/
    let _o = wtr::stdout(); /*own*/
}
pub fn now() -> u32 { 3 }
pub fn b() -> u32 {
    let t = std::time::Instant::now(); /*type*/
    let _ = t.elapsed();
    now() /*bare*/
}
"#,
        )],
        checks: &[
            Has("stdout", "/*own*/", "exact"),
            Not("stdout", "/*import*/", ""),
            Not("stdout", "/*path*/", ""),
            Has("now", "/*bare*/", "exact"),
            Not("now", "/*type*/", ""),
            NoOut("a", "wtr"),
        ],
    },
    // `launch` names one crate's `start`.
    Case {
        lang: "rust-renamed-reexport",
        files: &[
            (
                "core/Cargo.toml",
                "[package]\nname = \"core-a\"\nversion = \"0.1.0\"\n",
            ),
            (
                "core/src/lib.rs",
                "mod inner;\npub use inner::start as launch;\n",
            ),
            ("core/src/inner.rs", "pub fn start() -> u32 { 1 }\n"),
            (
                "store/Cargo.toml",
                "[package]\nname = \"store\"\nversion = \"0.1.0\"\n",
            ),
            ("store/src/lib.rs", "pub fn start() -> u32 { 2 }\n"),
            (
                "app/src/main.rs",
                r#"use core_a::launch;
fn main() {
    store::start(); /*store*/
    launch(); /*core*/
}
"#,
            ),
        ],
        checks: &[
            Has("launch", "/*core*/", "exact"),
            Not("launch", "/*store*/", ""),
            NoOut("launch", "store/src/lib.rs"),
            Has("start", "/*store*/", "exact"),
        ],
    },
    // A literal writes a field, a pattern reads it.
    Case {
        lang: "rust-struct-literal-field",
        files: &[(
            "src/lib.rs",
            r#"pub struct Config { pub limit: usize, pub name: String }
pub struct Rate { pub limit: usize }
pub fn short(limit: usize) -> Config {
    Config { limit, name: String::new() } /*short*/
}
pub fn long() -> Config {
    Config { limit: 3, name: String::new() } /*long*/
}
pub fn param(Config { limit, .. }: &Config) -> usize { *limit } /*param*/
pub fn arm(c: Config) -> usize {
    match c {
        Config { limit: l, .. } => l, /*arm*/
    }
}
pub fn list() -> Vec<Config> {
    vec![Config { limit: 1, name: String::new() }] /*macro*/
}
impl Config {
    pub fn new(limit: usize) -> Self {
        Self { limit, name: String::new() } /*self*/
    }
}
pub fn other() -> Rate { Rate { limit: 1 } } /*other*/
"#,
        )],
        checks: &[
            Has("Config.limit", "/*short*/", "exact: access: Config"),
            Has("Config.limit", "/*long*/", "exact: access: Config"),
            Has("Config.limit", "/*param*/", "exact: access: Config"),
            Has("Config.limit", "/*arm*/", "exact: access: Config"),
            Has("Config.limit", "/*macro*/", "exact: access: Config"),
            Has("Config.limit", "/*self*/", "exact: access: Config"),
            Not("Config.limit", "/*other*/", ""),
            Has("Config", "/*arm*/", "exact: pattern"),
        ],
    },
    // A handler passed by name is a use of it, a local of that name is not.
    Case {
        lang: "rust-function-as-value",
        files: &[
            (
                "src/handlers.rs",
                "pub fn create(x: u32) -> u32 { x + 1 }\n",
            ),
            (
                "src/main.rs",
                r#"mod handlers;
use handlers::create;
fn to(f: fn(u32) -> u32) -> u32 { f(1) }
fn main() {
    to(create); /*bare*/
    to(handlers::create); /*path*/
    let v: Vec<u32> = vec![1].into_iter().map(create).collect(); /*map*/
    let n = create(3); /*call*/
    println!("{} {}", v.len(), n);
}
fn local(create: fn(u32) -> u32) -> u32 {
    to(create) /*local*/
}
"#,
            ),
        ],
        checks: &[
            Has("create", "/*bare*/", "exact: function ref"),
            Has("create", "/*path*/", "exact: function ref"),
            Has("create", "/*map*/", "exact: function ref"),
            Has("create", "/*call*/", "exact: direct call"),
            Not("create", "/*local*/", ""),
        ],
    },
    // A function stored or returned is used there; a nearer name of the same text is not it.
    Case {
        lang: "rust-function-stored",
        files: &[(
            "src/main.rs",
            r#"fn item(x: i32) -> i32 { x }
static T: [fn(i32) -> i32; 1] = [item]; /*array*/
const C: fn(i32) -> i32 = item; /*const*/
fn a() -> fn(i32) -> i32 {
    item /*tail*/
}
fn b() -> fn(i32) -> i32 {
    return item; /*return*/
}
fn c() -> i32 {
    let g = item; /*let*/
    g(1)
}
fn d() -> Vec<fn(i32) -> i32> {
    vec![item] /*vec*/
}
fn e(item: i32) -> Vec<i32> {
    vec![item] /*param vec*/
}
fn f(v: Vec<i32>) -> [i32; 1] {
    for item in v {
        let x = item; /*loop let*/
        return [item]; /*loop array*/
    }
    let item = 3;
    [item] /*local array*/
}
fn g(o: Option<i32>) -> i32 {
    match o {
        Some(item) => item, /*arm*/
        None => 0,
    }
}
"#,
        )],
        checks: &[
            Has("item", "/*array*/", "exact: function ref"),
            Has("item", "/*const*/", "exact: function ref"),
            Has("item", "/*tail*/", "exact: function ref"),
            Has("item", "/*return*/", "exact: function ref"),
            Has("item", "/*let*/", "exact: function ref"),
            Has("item", "/*vec*/", "exact: function ref"),
            Not("item", "/*param vec*/", ""),
            Not("item", "/*loop let*/", ""),
            Not("item", "/*loop array*/", ""),
            Not("item", "/*local array*/", ""),
            Not("item", "/*arm*/", ""),
        ],
    },
    // `impl From<E> for io::Error` beside the repository's own `Error`.
    Case {
        lang: "rust-impl-for-foreign-path",
        files: &[
            (
                "src/lib.rs",
                r#"mod own;
use std::io;
pub struct Fault(String);
impl From<Fault> for io::Error {
    fn from(e: Fault) -> io::Error {
        io::Error::new(io::ErrorKind::Other, e.0)
    }
}
fn close(f: Fault) -> io::Result<()> {
    Err(io::Error::from(f)) /*foreign*/
}
fn wrap() -> own::Error {
    own::Error::from(1) /*own*/
}
"#,
            ),
            (
                "src/own.rs",
                "pub enum Error {\n    A,\n}\nimpl Error {\n    pub fn made() {}\n}\nimpl From<i32> for Error {\n    fn from(_: i32) -> Error {\n        Error::A\n    }\n}\n",
            ),
        ],
        checks: &[
            Has("Error.from", "/*foreign*/", "probable"),
            Has("Error.from", "/*own*/", "exact"),
        ],
    },
    // `module::function` as the sources write it, and a declaration's own words.
    Case {
        lang: "rust-module-function-query",
        files: &[
            (
                "src/main.rs",
                r#"mod messages;
mod other;
mod inline {
    pub fn only() {}
}
fn main() {
    messages::reset(); /*messages*/
    other::reset(); /*other*/
    inline::only(); /*inline*/
}
"#,
            ),
            ("src/messages.rs", "pub fn reset() {}\n"),
            ("src/other/mod.rs", "pub fn reset() {}\n"),
        ],
        checks: &[
            Def("messages::reset", "src/messages.rs"),
            Has("messages::reset", "/*messages*/", "exact"),
            Not("messages::reset", "/*other*/", ""),
            NoOut("messages::reset", "other/mod.rs"),
            Has("crate::other::reset", "/*other*/", "exact"),
            Not("crate::other::reset", "/*messages*/", ""),
            Has("inline::only", "/*inline*/", "exact"),
            Has("fn only", "/*inline*/", "exact: direct call"),
            Has("pub fn only", "/*inline*/", "exact: direct call"),
            Has(
                "pub(crate) async fn only",
                "/*inline*/",
                "exact: direct call",
            ),
        ],
    },
    // Two modules with one function name: a block's `use` ends with the block, and a module that
    // was not read decides nothing.
    Case {
        lang: "rust-module-function-twins",
        files: &[
            (
                "src/lib.rs",
                "mod app;\nmod cache;\nmod disk;\nmod local;\nmod prelude;\nmod sub;\n",
            ),
            ("src/disk.rs", "pub fn load(k: &str) {}\n"),
            ("src/cache.rs", "pub fn load(k: &str) {}\n"),
            ("src/prelude.rs", "pub use crate::cache::*;\n"),
            (
                "src/app.rs",
                r#"use crate::prelude::*;
pub fn run() {
    load("a"); /*glob*/
    crate::prelude::load("b"); /*unread*/
}
"#,
            ),
            (
                "src/local.rs",
                r#"use crate::cache::load;
pub fn top() {
    load("1"); /*file*/
}
pub fn inner() {
    use crate::disk::load;
    load("2"); /*block*/
}
pub fn deep() {
    {
        use crate::disk::load;
        load("3"); /*deep*/
    }
    load("4"); /*after*/
}
"#,
            ),
            ("src/sub.rs", "mod aa;\nmod bb;\nmod cc;\n"),
            ("src/sub/aa.rs", "pub fn get() {}\n"),
            ("src/sub/bb.rs", "pub fn get() {}\n"),
            (
                "src/sub/cc.rs",
                "use super::*;\nfn f() {\n    aa::get(); /*beside*/\n}\n",
            ),
        ],
        checks: &[
            Not("disk::load", "/*glob*/", ""),
            Not("disk::load", "/*unread*/", ""),
            Has("cache::load", "/*glob*/", "exact"),
            Has("cache::load", "/*unread*/", "exact"),
            Not("disk::load", "/*file*/", ""),
            Has("disk::load", "/*block*/", "exact"),
            Has("disk::load", "/*deep*/", "exact"),
            Not("disk::load", "/*after*/", ""),
            Has("cache::load", "/*file*/", "exact"),
            Not("cache::load", "/*block*/", ""),
            Not("cache::load", "/*deep*/", ""),
            Has("cache::load", "/*after*/", "exact"),
            Has("aa::get", "/*beside*/", "exact"),
            Not("bb::get", "/*beside*/", ""),
        ],
    },
    // A destructured parameter has the type its own type says.
    Case {
        lang: "rust-destructured-parameter",
        files: &[(
            "src/lib.rs",
            r#"use axum::Json;
pub struct Item { pub title: String }
impl Item { pub fn len(&self) -> usize { self.title.len() } }
pub struct Page<T>(pub Vec<T>);
pub struct Held<T>(pub T);
pub fn outside(Json(data): Json<Item>) -> usize {
    data.len(); /*json call*/
    data.title.len() /*json field*/
}
pub fn own(Held(data): Held<Item>) -> usize { data.len() } /*held*/
pub fn local(j: Held<Item>) -> usize {
    let Held(data) = j;
    data.len() /*let*/
}
pub fn dotted(j: Held<Item>) -> usize {
    j.0.title.len() /*dotted*/
}
pub fn page(Page(items): Page<Item>) -> usize { items.len() } /*page*/
pub fn tuple((a, n): (Item, usize)) -> usize { a.len() + n } /*tuple*/
pub fn each(v: Vec<(Item, u8)>) -> usize {
    v.iter().map(|(i, _): &(Item, u8)| i.len()).sum() /*closure*/
}
"#,
        )],
        checks: &[
            Has("Item.len", "/*json call*/", "exact"),
            Has("Item.title", "/*json field*/", "exact"),
            Has("Item.len", "/*held*/", "exact"),
            Has("Item.len", "/*let*/", "exact"),
            Has("Item.title", "/*dotted*/", "exact"),
            Not("Item.len", "/*page*/", ""),
            Has("Item.len", "/*tuple*/", "exact"),
            Has("Item.len", "/*closure*/", "exact"),
        ],
    },
    // Each language's pass counts only its own files' left-out calls.
    Case {
        lang: "mixed-filtered-count",
        files: &[
            (
                "Cart.java",
                r#"class Cart { public void add(int x) {} }
class Other { public void add(int x) {} }
class U { void m(Cart c, Other o) { c.add(1); /*hit*/ o.add(2); /*other*/ } }
"#,
            ),
            (
                "b.ts",
                r#"export class Bag { add(x: number): void {} }
export function f(b: Bag) { b.add(1); /*ts1*/ b.add(2); /*ts2*/ }
"#,
            ),
        ],
        checks: &[Out("Cart.add", "filtered 3 other")],
    },
    // A name no file read declares is outside only when it is known to be.
    Case {
        lang: "typescript-unexplained-names",
        files: &[
            (
                "a.ts",
                r#"export class Ctx { clear(): void {} }
export class Store { clear(): void {} }
"#,
            ),
            (
                "globals.d.ts",
                r#"import { Store } from "./a";
declare global { const appStore: Store; }
"#,
            ),
            (
                "use.ts",
                r#"import { s2 } from "@app/state";
import { pkg } from "pkg";
appStore.clear();
s2.clear();
pkg.clear();
localStorage.clear();
"#,
            ),
        ],
        checks: &[Out("Store.clear", "2 on a receiver of unknown type")],
    },
    // A local of a block an earlier `return` closes is not the later one of its name.
    Case {
        lang: "typescript-returns-of-blocks",
        files: &[(
            "a.ts",
            r#"export class Ctx { clear(): void {} }
export class Store { clear(): void {} }
function plain(c: boolean) { if (c) { const z = new Ctx(); return z; } const z = new Store(); return z; }
plain(true).clear(); /*plain*/
function obj(c: boolean) { if (c) { const z = new Ctx(); return { z }; } const z = new Store(); return { z }; }
obj(true).z.clear(); /*obj*/
export type Handler = (c: Ctx) => void;
export interface Plugin { make(): Handler; }
export const p: Plugin = { make() { return (c) => { c.clear(); /*method*/ }; } };
"#,
        )],
        checks: &[
            Has("Store.clear", "/*plain*/", "probable"),
            Has("Store.clear", "/*obj*/", "probable"),
            Out("Ctx.clear", "2 on a receiver of unknown type"),
            Has("Ctx.clear", "/*method*/", "exact"),
        ],
    },
    // Kotlin: `import LIMIT` names a declaration of the root package, which is no directory:
    // any file may declare it.
    Case {
        lang: "kotlin-root-import",
        files: &[
            ("src/Config.kt", "const val LIMIT = 5\n"),
            (
                "app/Main.kt",
                "package app\n\nimport LIMIT\n\nfun f() = LIMIT\n",
            ),
        ],
        checks: &[Has("LIMIT", "fun f() = LIMIT", "exact: read")],
    },
    // Java: a local of an initializer block belongs to no method; it is typed all the same.
    Case {
        lang: "java-initializer-local",
        files: &[(
            "Store.java",
            r#"import java.util.Properties;

class Store {
    String getProperty(String k) { return k; }
}

class Loader {
    static final String NAME;
    static {
        Properties props = new Properties();
        NAME = props.getProperty("name");
        Store store = new Store();
        store.getProperty("own");
    }
}
"#,
        )],
        checks: &[
            Has("Store.getProperty", "store.getProperty(\"own\")", "exact"),
            NoOut("Store.getProperty", "props.getProperty"),
            NoOut("Store.getProperty", "unknown type"),
        ],
    },
    // SQL: `dbo.Orders` names the table created in that schema; a table created without a
    // schema answers when the schema asked for has none.
    Case {
        lang: "sql-schema-qualified-table",
        files: &[
            (
                "schema.sql",
                "CREATE TABLE dbo.Orders (id INT);\nCREATE TABLE sales.Orders (id INT);\nCREATE TABLE Plain (id INT);\nCREATE TABLE status (id INT);\n",
            ),
            (
                "App.java",
                "class Order { int status() { return 1; } }\nclass Main { int f(Order o) { return o.status(); } }\n",
            ),
            (
                "q.sql",
                "SELECT id FROM dbo.Orders;\nSELECT id FROM dbo.Plain;\n",
            ),
            (
                "Billing.cs",
                "namespace Billing { class Invoices { void Pay() {} } }\n",
            ),
            ("b.sql", "CREATE TABLE billing.Invoices (id INT);\n"),
        ],
        checks: &[
            Out("dbo.Orders", "schema.sql:1 `type Orders`"),
            NoOut("dbo.Orders", "schema.sql:2"),
            Out("dbo.Orders", "q.sql:1"),
            Out("dbo.Plain", "schema.sql:3 `type Plain`"),
            // A class is no schema: its member is not the table of that name.
            NoOut("Order.status", "schema.sql"),
            // Another schema's uses are not this table's.
            Out("sales.Orders", "schema.sql:2 `type Orders`"),
            NoOut("sales.Orders", "q.sql:1"),
            // A class of the name beside the table is not hidden by it.
            Out("Billing.Invoices", "Billing.cs:1 `type Invoices`"),
            Out("Order.status", "App.java:1 [Order] `int status()`"),
        ],
    },
    // TS: a one-segment module under tsconfig `baseUrl` is the repository's file; a `paths` key
    // mapped into `node_modules` is a package, whatever repository file shares its tail.
    Case {
        lang: "ts-baseurl-module-and-vendored-path",
        files: &[
            (
                "tsconfig.json",
                r#"{ "compilerOptions": { "baseUrl": ".", "paths": { "vendor/*": ["node_modules/vendor/dist/*"], "@/*": ["src/*"] } } }"#,
            ),
            ("utils/index.ts", "export function fmt(): void {}\n"),
            ("events/index.ts", "export function once(): void {}\n"),
            (
                "src/node.ts",
                "import { once } from 'events';\nonce(); // m-node\n",
            ),
            ("src/api.ts", "export function load(): void {}\n"),
            (
                "src/main.ts",
                "import * as u from 'utils';\nimport * as v from 'vendor/api';\nimport * as mine from '@/api';\nu.fmt(); // m-base\nv.load(); // m-vendor\nmine.load(); // m-mine\n",
            ),
        ],
        checks: &[
            Has("fmt", "// m-base", "exact"),
            Has("load", "// m-mine", "exact"),
            Not("load", "// m-vendor", "exact"),
            // Node's own module of that name comes before a `baseUrl` directory.
            Not("once", "// m-node", "exact"),
        ],
    },
    // Vue: `<user-card>` and `<UserCard>` are one component, whichever a file writes and
    // whichever is asked for; the import of the `.vue` file makes the use `exact`.
    Case {
        lang: "vue-tag-both-spellings",
        files: &[
            (
                "web/UserCard.vue",
                "<template><div>x</div></template>\n<script setup lang=\"ts\">\ndefineProps<{ id: number }>()\n</script>\n",
            ),
            (
                "web/Pascal.vue",
                "<template>\n  <UserCard :id=\"1\" />\n</template>\n<script setup lang=\"ts\">\nimport UserCard from \"./UserCard.vue\"\n</script>\n",
            ),
            (
                "web/Kebab.vue",
                "<template>\n  <user-card :id=\"2\" />\n</template>\n<script>\nimport UserCard from \"./UserCard.vue\"\nexport default { components: { UserCard } }\n</script>\n",
            ),
            (
                "web/Global.vue",
                "<template>\n  <user-card :id=\"3\" />\n</template>\n",
            ),
        ],
        checks: &[
            Has("<user-card>", ":id=\"1\"", "exact"),
            Has("<user-card>", ":id=\"2\"", "exact"),
            Has("<user-card>", ":id=\"3\"", "exact"),
            Has("UserCard", ":id=\"1\"", "exact"),
            Has("UserCard", ":id=\"2\"", "exact"),
            Has("UserCard", ":id=\"3\"", "exact"),
            NoOut("UserCard", "2 def(s)"),
        ],
    },
    // Vue: a component registered for the whole app is imported in no template, and its
    // file need not spell its name: both come through the script that registers it.
    Case {
        lang: "vue-global-registration",
        files: &[
            ("src/UserCard.vue", "<template><div>x</div></template>\n"),
            (
                "src/main.ts",
                "import UserCard from './UserCard.vue';\ndeclare const app: any;\napp.component('UserCard', UserCard);\n",
            ),
            (
                "src/App.vue",
                "<template>\n  <user-card :id=\"7\" />\n</template>\n",
            ),
        ],
        checks: &[
            Has("UserCard", ":id=\"7\"", "exact"),
            Out("user-card", "`component UserCard (UserCard.vue)`"),
            Has("user-card", ":id=\"7\"", "exact"),
        ],
    },
    // Svelte: `<user-card>` is a custom element, not the component `UserCard`.
    Case {
        lang: "svelte-kebab-tag-is-no-component",
        files: &[
            ("UserCard.svelte", "<div>x</div>\n"),
            (
                "App.svelte",
                "<script>\n  import UserCard from \"./UserCard.svelte\";\n</script>\n<user-card id=\"1\" />\n<UserCard id=\"2\" />\n",
            ),
        ],
        checks: &[
            Has("UserCard", "id=\"2\"", "exact"),
            Not("UserCard", "id=\"1\"", ""),
        ],
    },
    // TS: `Omit<C, 'save'> & { save(): D }` has the other `save`; which members an `Omit` or
    // a `Pick` keeps is not evaluated, so a call through one is no `exact`.
    Case {
        lang: "ts-omit-override-is-not-exact",
        files: &[(
            "pp.ts",
            "class C { save(): void {} }\nclass D {}\ntype W = Omit<C, 'save'> & { save(x: number): D };\nexport function t(w: W) { w.save(1); } // om-over\n",
        )],
        checks: &[Not("C.save", "// om-over", "exact")],
    },
    // TS/JS: a module without a default export is a CommonJS one where its default import
    // compiles, and that import is what `require` gives.
    Case {
        lang: "ts-default-import-of-a-module-without-default",
        files: &[
            (
                "lib/cjs.js",
                "function legacy() {}\nmodule.exports = { legacy };\n",
            ),
            ("lib/api.ts", "export default { ping(): void {} };\n"),
            (
                "lib/named.ts",
                "const api = { ping(): void {} };\nexport default api;\n",
            ),
            (
                "main.ts",
                "import cjs from './lib/cjs';\nimport api from './lib/api';\nimport n from './lib/named';\ncjs.legacy(); // d-cjs\napi.ping(); // d-anon\nn.ping(); // d-named\n",
            ),
        ],
        checks: &[
            Has("legacy", "// d-cjs", "exact"),
            Has("ping", "// d-named", "exact"),
            // An anonymous default object is a type named after its file, not the object that
            // happens to be named like the import.
            Has("ping", "// d-anon", "exact"),
        ],
    },
    // Templates: `.user-card` asks for the class and `<user-card>` for the tag; the bare
    // name lists both.
    Case {
        lang: "web-class-query-is-not-a-tag-query",
        files: &[
            (
                "UserCard.vue",
                "<template><div>x</div></template>\n<style>\n.user-card { color: red; }\n</style>\n",
            ),
            (
                "Page.vue",
                "<template>\n  <user-card :id=\"1\" />\n  <UserCard :id=\"2\" />\n  <p class=\"user-card big\">y</p>\n</template>\n<script setup lang=\"ts\">\nimport UserCard from \"./UserCard.vue\"\n</script>\n",
            ),
        ],
        checks: &[
            Has(".user-card", "class=\"user-card big\"", "exact"),
            Not(".user-card", ":id=\"1\"", ""),
            Not(".user-card", ":id=\"2\"", ""),
            Has("<user-card>", ":id=\"1\"", "exact"),
            Has("<user-card>", ":id=\"2\"", "exact"),
            Not("<user-card>", "class=\"user-card big\"", ""),
            Has("user-card", "class=\"user-card big\"", "exact"),
            Has("user-card", ":id=\"1\"", "exact"),
        ],
    },
    // What a string interpolator returns is its own business.
    Case {
        lang: "scala-interpolator-is-no-string",
        files: &[(
            "Db.scala",
            "class Fragment {\n  def update(): Int = 1\n}\nclass Db {\n  def run(f: Fragment): Int = 1\n}\nclass Repo(db: Db) {\n  def go(id: Int): Unit = {\n    val q = sql\"delete $id\"\n    q.update() // s-value\n    db.run(sql\"select $id\") // s-arg\n  }\n}\n",
        )],
        checks: &[
            Has("Fragment.update", "// s-value", ""),
            Has("Db.run(Fragment)", "// s-arg", ""),
        ],
    },
    // A number is an `Int`, a `Long` or an `Any` by its use.
    Case {
        lang: "kotlin-number-fits-many-types",
        files: &[(
            "Repo.kt",
            "class Repo {\n    fun save(x: Any) {}\n    fun wait(ms: Long) {}\n}\nfun Int.toPx(): Int = this\nfun go(r: Repo) {\n    val n = 16\n    n.toPx() // k-value\n    r.save(5) // k-any\n    r.wait(5) // k-long\n    r.save(1.5) // k-float\n}\n",
        )],
        checks: &[
            Has("toPx", "// k-value", ""),
            Has("Repo.save(Any)", "// k-any", ""),
            Has("Repo.save(Any)", "// k-float", ""),
            Has("Repo.wait(Long)", "// k-long", ""),
        ],
    },
    Case {
        lang: "cpp-raw-string-is-a-char-pointer",
        files: &[(
            "p.cpp",
            "class Parser {\npublic:\n  int parse(const char* s) { return 1; }\n};\nint go(Parser p) {\n  return p.parse(R\"({\"a\": 1})\"); // c-raw\n}\n",
        )],
        checks: &[Has("Parser.parse(const char*)", "// c-raw", "")],
    },
    // The files an import may name are not only those of the asking language.
    Case {
        lang: "ts-alias-import-of-a-vue-file",
        files: &[
            (
                "src/Gate.vue",
                "<script lang=\"ts\">\nexport class Door { open(): void {} }\nexport const gate = new Door();\n</script>\n",
            ),
            (
                "src/other.ts",
                "export class Lid { open(): void {} }\nexport const gate = new Lid();\n",
            ),
            (
                "src/main.ts",
                "import { gate } from '@/Gate';\ngate.open(); // v-alias\n",
            ),
        ],
        checks: &[Has("Door.open", "// v-alias", "exact")],
    },
    Case {
        lang: "scala-self-type",
        files: &[
            (
                "Issues.scala",
                r#"trait Issues { def getIssue(i: Int): Int = i; def close(i: Int): Unit = () }
trait Other { def note(): Unit = () }
trait Accounts { def getIssue(i: Int): Int = 0 }
"#,
            ),
            (
                "Merge.scala",
                r#"trait Merge { self: Issues with Other =>
  def a = getIssue(1) // st-with
  def close(i: Int): Unit = ()
  def b = close(1) // st-own
  def c = note() // st-second
}
trait Merge3 { this: Issues & Other =>
  def a = this.getIssue(2) // st-this
}
trait Alone {
  def a = getIssue(3) // st-none
}
"#,
            ),
        ],
        checks: &[
            Has("Issues.getIssue", "// st-with", "exact"),
            Has("Issues.getIssue", "// st-this", "exact"),
            Has("Other.note", "// st-second", "exact"),
            Not("Accounts.getIssue", "// st-with", ""),
            Not("Accounts.getIssue", "// st-this", ""),
            Not("Issues.close", "// st-own", ""),
            Has("Merge.close", "// st-own", "exact"),
            Not("Issues.getIssue", "// st-none", "exact"),
        ],
    },
    Case {
        lang: "scala-element-of-a-collection",
        files: &[
            (
                "Hook.scala",
                r#"trait Hook { def created(i: Int): Unit = () }
trait Repo { def created(i: Int): Unit = () }
class Reg { def hooks: Seq[Hook] = Nil; val repos: Seq[Repo] = Nil; def nested: Seq[Option[Hook]] = Nil }
object Reg { def apply(): Reg = new Reg }
class Plugins
object Plugins { def apply(): Reg = new Reg }
"#,
            ),
            (
                "Use.scala",
                r#"class Use(r: Reg) {
  def a() = r.hooks.foreach(_.created(1)) // el-wildcard
  def b() = r.hooks.foreach(h => h.created(2)) // el-named
  def c() = r.repos.foreach(_.created(3)) // el-other
  def d() = r.hooks.filter(_ != null).foreach(_.created(4)) // el-kept
  def e() = r.nested.foreach(_.created(5)) // el-nested
  def f() = Reg().hooks.foreach(_.created(6)) // el-apply
  def g() = Plugins().hooks.foreach(_.created(7)) // el-factory
}
"#,
            ),
        ],
        checks: &[
            Has("Hook.created", "// el-wildcard", "exact"),
            Has("Hook.created", "// el-named", "exact"),
            Has("Hook.created", "// el-kept", "exact"),
            Has("Hook.created", "// el-apply", "exact"),
            Not("Hook.created", "// el-other", ""),
            Has("Repo.created", "// el-other", "exact"),
            Not("Repo.created", "// el-wildcard", ""),
            Out("Hook.created", "- Use.scala:6, 8"),
        ],
    },
    Case {
        lang: "scala-type-parameter-receiver",
        files: &[(
            "Box.scala",
            r#"trait Hook { def created(i: Int): Unit = () }
case class Part[T](global: T)
class Box[T <: Hook](xs: Seq[T], one: T) {
  def a() = xs.foreach(_.created(4)) // tp-element
  def b() = one.created(5) // tp-param
}
class Use(p: Part[Hook]) {
  def c() = Seq(1).foldLeft(p.global)((acc, x) => { acc.created(3); acc }) // tp-start
}
"#,
        )],
        // Not known to be a `Hook`, yet not left out in silence.
        checks: &[
            Has("Hook.created", "// tp-element", "probable"),
            Has("Hook.created", "// tp-param", "probable"),
            Has("Hook.created", "// tp-start", "probable"),
        ],
    },
    Case {
        lang: "scala-element-not-a-plain-type",
        files: &[
            (
                "Page.scala",
                "class Page[T] { def foreach(f: Repo => Unit): Unit = () }\n",
            ),
            (
                "Lib.scala",
                r#"trait Hook { def created(i: Int): Unit = () }
trait Repo { def created(i: Int): Unit = () }
class R { def groups: Seq[Seq[Hook]] = Nil; def load(i: Int): Seq[Hook] = Nil }
object T { type Handler = Hook }
"#,
            ),
            (
                "Use.scala",
                r#"class Use(r: R, pg: Page[Hook], gs: Seq[Seq[Hook]]) {
  def a() = r.load(0).foreach(_.created(1)) // np-load
  def b() = pg.foreach(_.created(2))
  def c() = r.groups(0).foreach(_.created(3))
  def d() = gs(0).foreach(_.created(4))
  def e[Elem <: Hook](xs: Seq[Elem]) = xs.foreach(_.created(5))
  def f(xs: Seq[_ <: Hook]) = xs.foreach(_.created(6))
  def g(xs: Seq[Hook with Repo]) = xs.foreach(_.created(7))
  def h(xs: Seq[T.Handler]) = xs.foreach(_.created(8))
}
"#,
            ),
        ],
        checks: &[
            Has("Hook.created", "// np-load", "exact"),
            Out("Hook.created", "- Use.scala:3, 4, 5, 6, 7, 8, 9"),
            Out("Hook.created", "1 call(s)"),
        ],
    },
    Case {
        lang: "scala-fold-start-and-shadowed-self-type",
        files: &[(
            "Main.scala",
            r#"class Other { def m(i: Int): Unit = () }
class Base { def m(i: Int): Unit = () }
class Sub extends Base
class Fact { def m(i: Int): Unit = () }
object Fact { def apply(): Other = new Other }
class LibF { def m(i: Int): Unit = () }
object LibF extends LibFactory[Other]
class Use {
  def a(xs: Seq[Base]) = xs.foldLeft(Fact())((a, b) => a.m(1)) // fs-apply
  def b(xs: Seq[Base]) = xs.foldLeft[Base](new Sub)((a, b) => a.m(2)) // fs-typed
  def c() = LibF().m(3) // fs-library
}
trait Issues { def getIssue(i: Int): Int = 0 }
trait Accounts { def getIssue(i: Int): Int = 0 }
trait Merge { self: Issues =>
  def a = new Accounts { def b = getIssue(1) } // ss-anonymous
  def c(getIssue: Int => Int) = getIssue(2) // ss-param
  def d = new Runnable { def run() = getIssue(3) } // ss-outer
}
"#,
        )],
        checks: &[
            Not("Fact.m", "// fs-apply", "exact"),
            Not("Sub.m", "// fs-typed", "exact"),
            Not("LibF.m", "// fs-library", "exact"),
            Not("Issues.getIssue", "// ss-anonymous", ""),
            Not("Issues.getIssue", "// ss-param", ""),
            Has("Issues.getIssue", "// ss-outer", "exact"),
        ],
    },
    Case {
        lang: "scala-fold",
        files: &[(
            "Opt.scala",
            r#"class Opt { def orElse(o: Opt): Opt = o }
class Req { def orElse(o: Req): Req = o }
object Use {
  def a(xs: Seq[Opt]) = xs.foldLeft(new Opt)(_.orElse(_)) // fo-wildcard
  def b(xs: Seq[Opt]) = xs.foldLeft(new Opt)((a, b) => a.orElse(b)) // fo-named
  def c(xs: Seq[Opt]) = xs.foldLeft(new Req)((a, b) => a.orElse(a)) // fo-start
  def d(xs: Seq[Opt]) = xs.foldLeft(new Req)((a, b) => { b.orElse(b); a }) // fo-element
}
"#,
        )],
        checks: &[
            Has("Opt.orElse", "// fo-wildcard", "exact"),
            Has("Opt.orElse", "// fo-named", "exact"),
            Not("Opt.orElse", "// fo-start", ""),
            Has("Req.orElse", "// fo-start", "exact"),
            Has("Opt.orElse", "// fo-element", "exact"),
            Not("Req.orElse", "// fo-element", ""),
        ],
    },
    Case {
        lang: "swift-library-extension",
        files: &[
            (
                "Env.swift",
                r#"import SwiftUI
extension View { func withEnv() -> some View { self } }
"#,
            ),
            (
                "Types.swift",
                r#"import SwiftUI
struct Screen: View { var body: some View { Text("a") } }
enum Ed { struct Main: View { var body: some View { Text("b") } } }
struct Own: View { func withEnv() -> Int { 1 } }
struct Plain { }
"#,
            ),
            (
                "Use.swift",
                r#"import SwiftUI
struct Root: View {
  var items: [Text]
  var body: some View {
    Text("x").withEnv() // le-library
    Screen().withEnv() // le-repo
    Ed.Main().withEnv() // le-nested
    items[0].withEnv() // le-unread
    withEnv() // le-self
    Own().withEnv() // le-own
    Plain().withEnv() // le-plain
  }
}
"#,
            ),
        ],
        checks: &[
            Has("View.withEnv", "// le-library", ""),
            Not("View.withEnv", "// le-library", "exact"),
            Has("View.withEnv", "// le-repo", ""),
            Has("View.withEnv", "// le-nested", ""),
            Has("View.withEnv", "// le-unread", "probable"),
            Has("View.withEnv", "// le-self", ""),
            Not("View.withEnv", "// le-own", "exact"),
            Not("View.withEnv", "// le-plain", ""),
            Has("Own.withEnv", "// le-own", "exact"),
        ],
    },
    Case {
        lang: "swift-environment-and-nested-type",
        files: &[(
            "App.swift",
            r#"import SwiftUI
class Client { func post() {} }
class Poster { func post() {} }
enum Ed { class Store { func save() {} } }
class Disk { func save() {} }
struct Screen: View {
  @Environment(Client.self) private var client
  @Environment(Poster.self) var poster
  @Environment(\.dismiss) private var other
  func go() {
    client.post() // en-type
    poster.post() // en-other
    other.post() // en-key
    let s = Ed.Store()
    s.save() // ns-local
    let d = Disk()
    d.save() // ns-other
  }
}
"#,
        )],
        checks: &[
            Has("Client.post", "// en-type", "exact"),
            Not("Client.post", "// en-other", ""),
            Has("Poster.post", "// en-other", "exact"),
            Not("Client.post", "// en-key", "exact"),
            Has("Store.save", "// ns-local", "exact"),
            Not("Store.save", "// ns-other", ""),
            Not("Disk.save", "// ns-local", ""),
        ],
    },
];

const HIERARCHY: &[Case] = &[
    Case {
        lang: "java",
        files: &[(
            "App.java",
            r#"class Base {
    void save(int n) {}
    void flush() { save(13); }
}
class Sub extends Base {
    void go() {
        save(10);
        this.save(11);
    }
}
class User {
    void run(Sub s) { s.save(12); }
}
"#,
        )],
        checks: &[
            Has("Base.save", "save(13)", "Base"),
            Has("Base.save", "save(10)", "Sub"),
            Has("Base.save", "this.save(11)", "Sub"),
            Has("Base.save", "s.save(12)", "Sub"),
        ],
    },
    Case {
        lang: "kotlin",
        files: &[(
            "App.kt",
            r#"open class Base {
    fun save(n: Int) {}
    fun flush() { save(13) }
}
class Sub : Base() {
    fun go() {
        save(10)
        this.save(11)
    }
}
fun run(s: Sub) { s.save(12) }
"#,
        )],
        checks: &[
            Has("Base.save", "save(13)", "Base"),
            Has("Base.save", "save(10)", "Sub"),
            Has("Base.save", "this.save(11)", "Sub"),
            Has("Base.save", "s.save(12)", "Sub"),
        ],
    },
    // Nested types of one simple name; the outer type, a qualifier or an import tells them apart.
    Case {
        lang: "kotlin",
        files: &[
            (
                "a/Login.kt",
                r#"package a
interface LoginContract {
    data class State(val busy: Boolean = false)
    sealed interface Event { data object Submit : Event }
}
"#,
            ),
            (
                "b/Mail.kt",
                r#"package b
interface MailContract {
    data class State(val count: Int = 0)
    sealed interface Event { data object Open : Event }
}
fun mail(e: MailContract.Event) = 1
sealed interface Choice { data object Blank : Choice }
enum class Mode { Blank, Full }
fun pick(c: Choice) = c == Choice.Blank
fun mode(m: Mode) = m == Mode.Blank
fun fresh() = MailContract.State(2)
"#,
            ),
            (
                "a/Vm.kt",
                r#"package a
import a.LoginContract.Event
import a.LoginContract.State
fun login(e: Event): State = State(busy = true)
"#,
            ),
            (
                "c/Both.kt",
                r#"package c
import a.LoginContract
import a.LoginContract.Event as LoginEvent
import b.MailContract
fun both(
    m: MailContract.Event,
    l: LoginContract.Event,
) = 1
fun renamed(e: LoginEvent) = 1
fun later(e: MailContract.Event) = 1
"#,
            ),
        ],
        checks: &[
            Has("LoginContract.Event", "fun login(e: Event)", "exact"),
            Not("LoginContract.Event", "fun mail(", ""),
            Has("LoginContract.Event", "m: MailContract.Event", "exact"),
            Has("LoginContract.Event", "fun renamed(", "exact"),
            Not("MailContract.Event", "fun renamed(", ""),
            Def("MailContract.Event", "b/Mail.kt:4"),
            Has("MailContract.Event", "fun mail(", "exact"),
            Not("MailContract.Event", "fun login(", ""),
            Def("MailContract.State", "b/Mail.kt:3"),
            Has("Choice.Blank", "c == Choice.Blank", "exact"),
            Not("Choice.Blank", "m == Mode.Blank", ""),
            Has("MailContract.State", "MailContract.State(2)", "exact"),
            Not("MailContract.State", "State(busy", ""),
        ],
    },
    // An unqualified call in a lambda with a receiver is made on that receiver.
    Case {
        lang: "kotlin",
        files: &[(
            "App.kt",
            r#"class Conf {
    fun add(s: String) {}
}
class Screen(private val conf: Conf) {
    fun add(s: String) {}
    fun viaApply() = conf.apply { add("apply") }
    fun viaWith() = with(conf) { add("with") }
    fun viaBuilder() = build { add("builder") }
    fun nested() { conf.run { this.add("run"); this@Screen.add("label") } }
    fun plain() = conf.let { add("let") }
    fun library() = someLibrary { add("library") }
    fun parens() = build({ add("parens") })
    fun named() = build(init = { add("named") })
    fun own() = test { add("own test") }
    fun Conf.extended() { add("extended") }
}
fun test(block: Conf.() -> Unit) {}
fun build(init: Conf.() -> Unit) = Conf().apply(init)
"#,
        )],
        checks: &[
            Has("Conf.add", "add(\"apply\")", "exact"),
            Has("Conf.add", "add(\"with\")", "exact"),
            Has("Conf.add", "add(\"builder\")", "exact"),
            Has("Conf.add", "this.add(\"run\")", "exact"),
            Not("Screen.add", "add(\"apply\")", ""),
            Not("Screen.add", "add(\"with\")", ""),
            Not("Screen.add", "add(\"builder\")", ""),
            Has("Screen.add", "this@Screen.add(\"label\")", "exact"),
            Has("Screen.add", "add(\"let\")", "exact"),
            Has("Screen.add", "add(\"library\")", "probable"),
            Has("add", "add(\"library\")", "probable: Screen"),
            Has("Conf.add", "add(\"parens\")", "exact"),
            Has("Conf.add", "add(\"named\")", "exact"),
            Has("Conf.add", "add(\"own test\")", "exact"),
            Has("Conf.add", "add(\"extended\")", "exact"),
            Not("Screen.add", "add(\"named\")", ""),
        ],
    },
    // Companion properties, enum entries and type aliases are definitions.
    Case {
        lang: "kotlin",
        files: &[(
            "App.kt",
            r#"class Home {
    fun open() = put(EXTRA_REF)
    private fun put(k: String) = k
    companion object {
        const val EXTRA_REF = "ref"
    }
}
enum class Mode(val label: String) {
    FAST("f"),
    SLOW("s"),
}
typealias Labels = Map<String, Home>
fun use(l: Labels) = Home.EXTRA_REF + Mode.FAST
"#,
        )],
        checks: &[
            Def("EXTRA_REF", "App.kt:5"),
            Def("Home.EXTRA_REF", "App.kt:5"),
            Has("Home.EXTRA_REF", "Home.EXTRA_REF", ""),
            Def("FAST", "App.kt:9"),
            Def("Labels", "App.kt:12"),
            Has("Labels", "fun use(l: Labels)", "exact"),
        ],
    },
    // A property by its bare name, whatever its default is, and in outlines.
    Case {
        lang: "kotlin",
        files: &[(
            "App.kt",
            r#"class Settings(
    val note: String? = null,
    val quiet: Boolean = false,
    val loud: Boolean = true,
)
class Repo(private val s: Settings) {
    val lazily by lazy { 1 }
    fun show() = if (s.quiet) s.note else s.loud
}
open class Page(protected val text: String)
class Front(t: String) : Page(t) {
    fun size() = text.length
    fun hidden() = listOf("a").map { text -> text.lowercase() }
    fun looped() { for (text in listOf("b")) text.reversed() }
}
fun late() = someLibrary { text.trim() }
fun other(text: String) = text.uppercase()
"#,
        )],
        checks: &[
            Def("note", "App.kt:2"),
            Def("quiet", "App.kt:3"),
            Def("loud", "App.kt:4"),
            Def("lazily", "App.kt:7"),
            Has("note", "s.note", ""),
            Has("Settings.quiet", "s.quiet", "Settings"),
            Has("text", "text.length", "hierarchy"),
            Has("text", "text.trim()", "unresolved"),
            Not("text", "text.uppercase()", ""),
            Not("text", "text.lowercase()", ""),
            Not("text", "text.reversed()", ""),
            Def("App.kt", "loud"),
            Def("App.kt", "lazily"),
        ],
    },
    // Every place a type is named in an expression or a delegation.
    Case {
        lang: "kotlin",
        files: &[(
            "App.kt",
            r#"interface Shape
open class Ref(val id: Int)
class MyErr : RuntimeException()
fun isRef(x: Any) = x is Ref
fun asRef(x: Any) = x as? Ref
fun branch(x: Any) = when (x) {
    is Ref -> 1
    else -> 0
}
fun literal() = Ref::class
fun argument() = listOf<Ref>()
fun guarded() {
    try { println() } catch (e: MyErr) { println(e) }
}
val anonymous = object : Shape {}
class Wrapped(s: Shape) : Shape by s { fun f() = 1 }
"#,
        )],
        checks: &[
            Has("Ref", "x is Ref", "exact"),
            Has("Ref", "x as? Ref", "exact"),
            Has("Ref", "is Ref -> 1", "exact"),
            Has("Ref", "Ref::class", "exact"),
            Has("Ref", "listOf<Ref>()", "exact"),
            Has("MyErr", "catch (e: MyErr)", "exact"),
            Has("Shape", "object : Shape", ""),
            Has("Shape", "Shape by s", ""),
        ],
    },
    // The function a lambda is passed to decides its receiver; a property is no function, and
    // `this@label` of one of several receivers is not read.
    Case {
        lang: "kotlin-lambda-callee",
        files: &[(
            "Recv.kt",
            r#"package z
class Conf { fun render() {}
  val status: String = "" }
class Editor { fun update(block: Conf.() -> Unit) {} }
class Invoice { fun render() {} }
class ViewModel(val state: MutableStateFlow<Int>, val editor: Editor, val conf: Conf, val invoice: Invoice) {
    fun render() {}
    fun status() {}
    fun load() {
        state.update { render(); 1 } // r-library
        editor.update { render() } // r-own
        lost().update { render() } // r-lost
        conf.apply { status() } // r-property
        conf.run { invoice.apply { this@run.render() } } // r-label
        conf.apply { this@apply.render() } // r-only-label
        conf.run { this.apply { render() } } // r-this
    }
    fun Conf.close() { invoice.apply { this@close.render() } } // r-ext-label
}
"#,
        )],
        checks: &[
            Has("ViewModel.render", "// r-library", "exact"),
            Not("Conf.render", "// r-library", ""),
            Has("Conf.render", "// r-own", "exact"),
            Not("Conf.render", "// r-lost", "exact"),
            Has("ViewModel.status", "// r-property", "exact"),
            Not("Conf.status", "// r-property", ""),
            Not("Invoice.render", "// r-label", "exact"),
            Not("Invoice.render", "// r-ext-label", "exact"),
            Has("Conf.render", "// r-only-label", "exact"),
            Has("Conf.render", "// r-this", "exact"),
            Not("ViewModel.render", "// r-this", ""),
        ],
    },
    // The function is an extension the class declares, called in a lambda of a file no scan read
    // (`Outer.kt` does not name `check`): weaker, not dropped.
    Case {
        lang: "kotlin-lambda-callee-extension",
        files: &[
            (
                "Robot.kt",
                r#"package z
class Robot { fun check() {} }
class Other { fun check() {} }
class Screen {
    fun plain(s: Storage) { s.edit { check() } } // x-extension
    fun nested() = runOuter { robot { check() } } // x-member-extension
    private fun Ctx.robot(block: suspend Robot.() -> Unit) {}
}
class Storage
fun <T> Storage.edit(block: Robot.() -> T) {}
"#,
            ),
            (
                "Outer.kt",
                "package z\ninterface Ctx { val n: Int }\nfun runOuter(body: Ctx.() -> Unit) {}\n",
            ),
        ],
        checks: &[
            Has("Robot.check", "// x-extension", "exact"),
            Has(
                "Robot.check",
                "// x-member-extension",
                "Robot (lambda receiver)",
            ),
            Not("Other.check", "// x-member-extension", ""),
        ],
    },
    Case {
        lang: "kotlin-nested-type-qualifiers",
        files: &[(
            "Nest.kt",
            r#"package z
class Box<T> { inner class Event(val v: T) }
class Host { companion object { class Event } }
fun boxed(e: Box<Map<String, Int>>.Event) {} // q-args
fun other(e: Host.Companion.Event) {} // q-companion
"#,
        )],
        checks: &[
            Has("Box.Event", "// q-args", ""),
            Not("Box.Event", "// q-companion", ""),
            Has("Host.Event", "// q-companion", ""),
            Not("Host.Event", "// q-args", "exact"),
        ],
    },
    Case {
        lang: "csharp",
        files: &[(
            "App.cs",
            r#"class Base {
    public void Save(int n) {}
    void Flush() { Save(13); }
}
class Sub : Base {
    void Go() {
        Save(10);
        this.Save(11);
    }
}
class User {
    void Run(Sub s) { s.Save(12); }
}
"#,
        )],
        checks: &[
            Has("Base.Save", "Save(13)", "Base"),
            Has("Base.Save", "Save(10)", "Sub"),
            Has("Base.Save", "this.Save(11)", "Sub"),
            Has("Base.Save", "s.Save(12)", "Sub"),
        ],
    },
    Case {
        lang: "csharp-var-generic-new",
        files: &[(
            "App.cs",
            r#"using System.Collections.Generic;
using System.Linq;
class Order { public string Name { get; set; } public void Ship() {} }
class Other { public string Name { get; set; } public void Ship() {} }
class Cart { public void Clear() {} }
class Result<T> { public void AddError(string e) {} }
class App {
    void Run() {
        var carts = new List<Cart>();
        carts.Clear();
        var res = new Result<Order>();
        res.AddError("x");
        var l3 = new List<Order>();
        var a = l3.Where(o => o.Name == "x");
        l3.ForEach(z => z.Ship());
        var m = new Dictionary<Other, Order>();
        foreach (var v in m.Values) v.Ship();
        foreach (var k in m.Keys) k.Ship();
        m.Values.ToList().ForEach(w => w.Ship());
    }
}
"#,
        )],
        checks: &[
            Has("Order.Name", "o.Name == \"x\"", "Order"),
            Has("Order.Ship", "z.Ship()", "Order"),
            Not("Other.Ship", "z.Ship()", ""),
            Has("Order.Ship", "v.Ship()", "Order (element)"),
            Has("Other.Ship", "k.Ship()", "Other (element)"),
            Not("Order.Ship", "k.Ship()", ""),
            Has("Order.Ship", "w.Ship()", "Order"),
            Not("Cart.Clear", "carts.Clear()", ""),
            Has("Result.AddError", "res.AddError(\"x\")", "Result"),
        ],
    },
    Case {
        lang: "csharp-element-import-alias",
        files: &[(
            "App.cs",
            r#"using System.Collections.Generic;
using System.Linq;
using O = Shop.Models.Order;
namespace Shop.Models { class Order { public void Ship() {} } }
class Other { public void Ship() {} }
class App {
    void Run(List<O> xs) {
        foreach (var x in xs) x.Ship();
        xs.ToList().ForEach(y => y.Ship());
        var d = new Dictionary<string, O>();
        foreach (var v in d.Values) v.Ship();
    }
}
"#,
        )],
        checks: &[
            Has("Order.Ship", "x.Ship()", "Order"),
            Has("Order.Ship", "y.Ship()", "Order"),
            Has("Order.Ship", "v.Ship()", "Order"),
            Not("Other.Ship", "v.Ship()", ""),
        ],
    },
    Case {
        lang: "csharp-indexer-element",
        files: &[(
            "App.cs",
            r#"using System.Collections.Generic;
class Order { public void Ship() {} }
class Other { public void Ship() {} }
class App {
    Dictionary<string, Order> f = new();
    void Run(Dictionary<string, Order> p, List<Order> xs) {
        var m = new Dictionary<string, Order>();
        m["a"].Ship();
        p["b"].Ship();
        f["c"].Ship();
        xs[0].Ship();
        var l = new List<Order>();
        l[1].Ship();
        var one = m["d"];
        one.Ship();
        var o = p["e"];
        o.Ship();
    }
}
"#,
        )],
        checks: &[
            Has("Order.Ship", "m[\"a\"].Ship()", "Order"),
            Has("Order.Ship", "p[\"b\"].Ship()", "Order"),
            Has("Order.Ship", "f[\"c\"].Ship()", "Order"),
            Has("Order.Ship", "xs[0].Ship()", "Order"),
            Has("Order.Ship", "l[1].Ship()", "Order"),
            Has("Order.Ship", "one.Ship()", "Order"),
            Has("Order.Ship", "o.Ship()", "Order"),
            Not("Other.Ship", "m[\"a\"].Ship()", ""),
        ],
    },
    Case {
        lang: "csharp-indexer-nested",
        files: &[(
            "App.cs",
            r#"using System.Collections.Generic;
using System.Linq;
class Foo { public void Ship() {} public Foo Child; }
class Cell { public void Ship() {} }
class Grid { public void Ship() {} public Cell this[int i] { get { return null; } } }
class Bar { public void Ship() {} }
class Holder { public Bar Child; }
class BaseSvc { protected Foo Helper; }
class SubSvc : BaseSvc { void Go() { base.Helper.Ship(); } }
class App {
    List<Grid> grids; Dictionary<string, Grid> byName;
    void Run(List<List<Foo>> n, Dictionary<string, List<Foo>> b, Grid g, Holder[] arr, Grid[] ga) {
        grids[0].Ship();
        byName["k"].Ship();
        ga[0].Ship();
        n[0][1].Ship();
        var u = n[0];
        u[1].Ship();
        b["k"].First().Ship();
        g[0].Ship();
        var z = g[1];
        z.Ship();
        arr[0].Child.Ship();
    }
}
"#,
        )],
        checks: &[
            Has("Foo.Ship", "n[0][1].Ship()", "Foo"),
            Has("Foo.Ship", "u[1].Ship()", "Foo"),
            Has("Foo.Ship", "b[\"k\"].First().Ship()", "Foo"),
            Has("Cell.Ship", "g[0].Ship()", "Cell"),
            Has("Cell.Ship", "z.Ship()", "Cell"),
            Not("Grid.Ship", "g[0].Ship()", ""),
            Has("Grid.Ship", "grids[0].Ship()", "Grid"),
            Has("Grid.Ship", "byName[\"k\"].Ship()", "Grid"),
            Has("Grid.Ship", "ga[0].Ship()", "Grid"),
            Not("Cell.Ship", "grids[0].Ship()", ""),
            Has("Foo.Ship", "base.Helper.Ship()", "Foo"),
            Has("Bar.Ship", "arr[0].Child.Ship()", "Bar"),
            Not("Foo.Ship", "arr[0].Child.Ship()", ""),
        ],
    },
    Case {
        lang: "java-var-generic-new",
        files: &[(
            "App.java",
            r#"import java.util.*;
class Order { void ship() {} }
class Other { void ship() {} }
class App {
    void run() {
        var l = new ArrayList<Order>();
        l.forEach(o -> o.ship());
        for (var x : l) { x.ship(); }
    }
}
"#,
        )],
        checks: &[
            Has("Order.ship", "o.ship()", "Order"),
            Has("Order.ship", "x.ship()", "Order"),
            Not("Other.ship", "o.ship()", ""),
        ],
    },
    Case {
        lang: "scala",
        files: &[(
            "App.scala",
            r#"class Base {
  def save(n: Int): Unit = {}
  def flush(): Unit = { save(13) }
}
class Sub extends Base {
  def go(): Unit = {
    save(10)
    this.save(11)
  }
}
object User {
  def run(s: Sub): Unit = { s.save(12) }
}
"#,
        )],
        checks: &[
            Has("Base.save", "save(13)", "Base"),
            Has("Base.save", "save(10)", "Sub"),
            Has("Base.save", "this.save(11)", "Sub"),
            Has("Base.save", "s.save(12)", "Sub"),
        ],
    },
    Case {
        lang: "vb",
        files: &[(
            "App.vb",
            r#"Class Base
    Public Sub Save(n As Integer)
    End Sub
    Sub Flush()
        Save(13)
    End Sub
End Class
Class Sub2
    Inherits Base
    Sub Go()
        Save(10)
        Me.Save(11)
    End Sub
End Class
Class User
    Sub Run(s As Sub2)
        s.Save(12)
    End Sub
End Class
"#,
        )],
        checks: &[
            Has("Base.Save", "Save(13)", "Base"),
            Has("Base.Save", "Save(10)", "Sub2"),
            Has("Base.Save", "Me.Save(11)", "Sub2"),
            Has("Base.Save", "s.Save(12)", "Sub2"),
        ],
    },
    Case {
        lang: "cpp",
        files: &[(
            "app.cpp",
            r#"class Base {
public:
    void save(int n) {}
    void flush() { save(13); }
};
class Sub : public Base {
public:
    void go() {
        save(10);
        this->save(11);
    }
};
void run(Sub* s) { s->save(12); }
"#,
        )],
        checks: &[
            Has("Base.save", "save(13)", "Base"),
            Has("Base.save", "save(10)", "Sub"),
            Has("Base.save", "this->save(11)", "Sub"),
            Has("Base.save", "s->save(12)", "Sub"),
        ],
    },
    Case {
        lang: "swift",
        files: &[(
            "App.swift",
            r#"class Base {
    func save(_ n: Int) {}
    func flush() { save(13) }
}
class Sub: Base {
    func go() {
        save(10)
        self.save(11)
    }
}
func run(s: Sub) { s.save(12) }
"#,
        )],
        checks: &[
            Has("Base.save", "save(13)", "Base"),
            Has("Base.save", "save(10)", "Sub"),
            Has("Base.save", "self.save(11)", "Sub"),
            Has("Base.save", "s.save(12)", "Sub"),
        ],
    },
    Case {
        lang: "dart",
        files: &[(
            "app.dart",
            r#"class Base {
  void save(int n) {}
  void flush() { save(13); }
}
class Sub extends Base {
  void go() {
    save(10);
    this.save(11);
  }
}
void run(Sub s) { s.save(12); }
"#,
        )],
        checks: &[
            Has("Base.save", "save(13)", "Base"),
            Has("Base.save", "save(10)", "Sub"),
            Has("Base.save", "this.save(11)", "Sub"),
            Has("Base.save", "s.save(12)", "Sub"),
        ],
    },
    Case {
        lang: "python",
        files: &[(
            "app.py",
            r#"class Base:
    def save(self, n):
        pass


class Sub(Base):
    def go(self):
        self.save(11)


def run(s: Sub):
    s.save(12)
"#,
        )],
        checks: &[
            Has("Base.save", "self.save(11)", "Sub"),
            Has("Base.save", "s.save(12)", "Sub"),
        ],
    },
    Case {
        lang: "typescript",
        files: &[(
            "app.ts",
            r#"class Base {
  save(n: number): void {}
}
class Sub extends Base {
  go(): void { this.save(11); }
}
function run(s: Sub): void { s.save(12); }
"#,
        )],
        checks: &[
            Has("Base.save", "this.save(11)", "Sub"),
            Has("Base.save", "s.save(12)", "Sub"),
        ],
    },
    Case {
        lang: "php",
        files: &[(
            "app.php",
            r#"<?php
class Base {
    public function save(int $n): void {}
}
class Sub extends Base {
    public function go(): void { $this->save(11); }
}
function run(Sub $s): void { $s->save(12); }
"#,
        )],
        checks: &[
            Has("Base.save", "$this->save(11)", "Sub"),
            Has("Base.save", "$s->save(12)", "Sub"),
        ],
    },
    // `?T` and `null|T` hold a `T`; a closure's parameter is its own variable.
    Case {
        lang: "php-nullable",
        files: &[(
            "a.php",
            r#"<?php
class Song {
    public function ping(): void {}
    public function twin(?self $o): void { $o->ping(); } // self
}
class Rival { public function ping(): void {} }
class Svc {
    private ?Song $f = null;
    public function p(?Song $s): void { $s->ping(); } // param
    public function u(null|Song $s): void { $s->ping(); } // union
    public function f(): void { $this->f?->ping(); } // field
    public function r(): ?Song { return $this->f; }
    public function v(): void { $this->r()->ping(); } // return
    public function c(Rival $s): void {
        $g = function (?Song $s) { $s->ping(); }; // closure
        $h = fn ($s) => $s->ping(); // untyped
        $s->ping(); // rival
        $i = function (Song $t) { $t = new Rival(); $t->ping(); }; // reassigned
        $j = fn (Song|Rival $t) => $t->ping(); // either
        $k = fn (false|Song $t) => $t->ping(); // one-class
    }
}
"#,
        )],
        checks: &[
            Has("Song.ping", "// self", "exact"),
            Has("Song.ping", "// param", "exact"),
            Has("Song.ping", "// union", "exact"),
            Has("Song.ping", "// field", "exact"),
            Has("Song.ping", "// return", "exact"),
            Has("Song.ping", "// closure", "exact"),
            Not("Song.ping", "// rival", ""),
            Has("Rival.ping", "// rival", "exact"),
            Not("Rival.ping", "// untyped", ""),
            Not("Rival.ping", "// closure", ""),
            Has("Rival.ping", "// reassigned", "exact"),
            Not("Song.ping", "// reassigned", ""),
            Has("Song.ping", "// one-class", "exact"),
            Has("Song.ping", "// either", "probable: one of Song | Rival"),
            Out("Song.ping", "1 on a receiver of unknown type"),
        ],
    },
    Case {
        lang: "php-type-uses",
        files: &[(
            "a.php",
            r#"<?php
namespace App;
class Boom extends \RuntimeException {}
class Ctl {
    const ZERO = 0;
    public static int $count = 0;
    public function index(): void {}
    public function on(): void {}
    public function reg(): array {
        return [$this, 'on']; // this-callable
    }
}
#[Ctl] // attribute
class User {
    public function a($x): bool { return $x instanceof Ctl; } // instanceof
    public function b(int $n = Ctl::ZERO): int { return $n; } // default
    public function c(): int { return Ctl::$count; } // static-prop
    public function d($x): \Closure { return fn (): ?Ctl => $x; } // closure-return
    public function e(): void {
        try { $this->a(1); }
        catch (Boom | \LogicException $e) {} // catch
    }
}
Route::get('/a', [Ctl::class, 'index']); // callable
Route::get('/b', \App\Ctl::class); // literal
$data = ['index', 'on']; // data
"#,
        )],
        checks: &[
            Has("Ctl", "// callable", "exact: class literal"),
            Has("Ctl", "// literal", "exact: class literal"),
            Has("Ctl", "// attribute", "exact: attribute"),
            Has("Ctl", "// instanceof", "exact: instanceof"),
            Has("Ctl", "// default", "exact: static"),
            Has("Ctl", "// static-prop", "exact: static"),
            Has("Ctl", "// closure-return", "exact: return"),
            Has("Boom", "// catch", "exact: catch"),
            Has("Ctl.index", "// callable", "exact: method ref: Ctl"),
            Has("Ctl.on", "// this-callable", "exact: method ref: Ctl"),
            Not("Ctl.index", "// data", ""),
            Not("Ctl.on", "// data", ""),
        ],
    },
    Case {
        lang: "php-constants",
        files: &[(
            "a.php",
            r#"<?php
enum Suit: string {
    const Wild = self::Spades; // wild-def
    case Hearts = 'h';
    case Spades = 's'; // spades-def
    public function label(): string { return ''; }
    public static function pick(): self { return static::Hearts; } // pick
}
class Limits {
    public const int MAX = 1, MIN = 0;
    protected static ?int $cached = null;
    public function get(): ?int { return static::$cached; } // cached
}
class Tight extends Limits {
    public function low(): int { return self::MIN; } // inherited
}
class Other {
    const MAX = 2;
    public function label(): string { return ''; }
    public function own(): int { return self::MAX; } // other
}
function run(): int {
    $s = Suit::Spades;
    $s->label(); // var
    Suit::Hearts->label(); // case
    Suit::Wild->label(); // const
    return Limits::MAX; // max
}
"#,
        )],
        checks: &[
            Def("Suit.Spades", "case Spades = 's'"),
            Has("Suit.Spades", "// wild-def", "exact: access: Suit"),
            Has("Suit.Hearts", "// pick", "exact: access: Suit"),
            Has("Suit.Hearts", "// case", "exact: access: Suit"),
            Has("Limits.MAX", "// max", "exact: access: Limits"),
            Not("Limits.MAX", "// other", ""),
            Has("Limits.MIN", "// inherited", "hierarchy: access: Tight"),
            Has("Limits.cached", "// cached", "exact: access: Limits"),
            Has("Suit.label", "// var", "exact: Suit"),
            Has("Suit.label", "// case", "exact: Suit"),
            Has("Suit.label", "// const", "exact: Suit"),
            Not("Other.label", "// case", ""),
        ],
    },
    // `static::` is the called class, `parent::` the base; a trait's parent is not known, nor is
    // an anonymous class's here. A direct chain from a static call has that call's type.
    Case {
        lang: "php-static-scopes",
        files: &[(
            "a.php",
            r#"<?php
class Factory {
    public static function create(): string { return static::find(); } // static
    public static function find(): string { return ''; }
}
class Child extends Factory {
    public static function create(): string { return parent::create(); } // parent
}
class Rival {
    public static function create(): string { return ''; }
    public static function find(): string { return ''; }
}
trait Makes {
    public static function make(): string { return parent::create(); } // trait
}
class Builder { public function stored(): self { return $this; } }
class Shelf { public function stored(): self { return $this; } }
class Song { public static function query(): Builder { return new Builder(); } }
class Repo {
    public function a(): object { return Song::query()->stored(); } // chain
    public function b(): object { return self::builder()->stored(); } // self-chain
    public static function builder(): ?Builder { return null; }
}
"#,
        )],
        checks: &[
            Has("Factory.find", "// static", "exact: Factory"),
            Not("Rival.find", "// static", ""),
            Has("Factory.create", "// parent", "exact: Factory (super)"),
            Not("Child.create", "// parent", ""),
            Not("Factory.create", "// trait", ""),
            Out("Factory.create", "1 on a receiver of unknown type"),
            Has("Builder.stored", "// chain", "exact: Builder"),
            Has("Builder.stored", "// self-chain", "exact: Builder"),
            Not("Shelf.stored", "// chain", ""),
        ],
    },
    // `parent::make()` returning `static` gives the class that runs it, not the parent.
    Case {
        lang: "php-parent-result",
        files: &[(
            "a.php",
            r#"<?php
class Base {
    public static function make(): static { return new static(); }
    public function save(): void {}
}
class Kid extends Base {
    public function save(): void {}
    public static function make(): static {
        $k = parent::make(); // make
        $k->save(); // save
        return $k;
    }
}
"#,
        )],
        checks: &[
            Has("Base.make", "// make", "exact: Base (super)"),
            Has("Kid.save", "// save", "probable"),
            Has("Base.save", "// save", "probable"),
        ],
    },
    // A name written with its namespace is that class, whatever the file imports.
    Case {
        lang: "php-qualified-scope",
        files: &[
            (
                "one.php",
                "<?php\nnamespace App\\One;\nclass Ctl {\n  const MAX = 1;\n  public static function run(): void {}\n}\n",
            ),
            (
                "two.php",
                "<?php\nnamespace App\\Two;\nclass Ctl {\n  const MAX = 2;\n  public static function run(): void {}\n}\n",
            ),
            (
                "use.php",
                "<?php\nnamespace App;\nuse App\\One\\Ctl;\n\\App\\Two\\Ctl::run(); // two-call\n$a = [\\App\\Two\\Ctl::class, 'run']; // two-ref\necho \\App\\Two\\Ctl::MAX; // two-const\nCtl::run(); // one-call\necho Ctl::MAX; // one-const\n",
            ),
        ],
        checks: &[
            Has("two.php Ctl.run", "// two-call", "exact"),
            Has("two.php Ctl.run", "// two-ref", "exact: method ref"),
            Not("one.php Ctl.run", "// two-call", ""),
            Not("one.php Ctl.run", "// two-ref", ""),
            Has("one.php Ctl.run", "// one-call", "exact"),
            Has("one.php Ctl.MAX", "// one-const", "exact"),
            Not("one.php Ctl.MAX", "// two-const", ""),
        ],
    },
    Case {
        lang: "php-vendor-same-name",
        files: &[
            (
                "app/Route.php",
                "<?php\nnamespace App;\nclass Route {\n  const GET = 'get';\n  public static array $all = [];\n  public function index(): void {}\n}\n",
            ),
            (
                "own.php",
                "<?php\nuse App\\Route;\necho Route::GET; // own-const\n$x = Route::$all; // own-static\n$r = [Route::class, 'index']; // own-ref\n",
            ),
            (
                "vendor.php",
                "<?php\nuse Illuminate\\Routing\\Route;\necho Route::GET; // vendor-const\n$x = Route::$all; // vendor-static\n$r = [Route::class, 'index']; // vendor-ref\n",
            ),
        ],
        checks: &[
            Has("Route.GET", "// own-const", "exact"),
            Has("Route.all", "// own-static", "exact"),
            Has("Route.index", "// own-ref", "exact: method ref"),
            Not("Route.GET", "// vendor-const", ""),
            Not("Route.all", "// vendor-static", ""),
            Not("Route.index", "// vendor-ref", ""),
        ],
    },
    // A class is the one its namespace names, written out or by the file's import, alias or group.
    Case {
        lang: "php-class-by-its-written-namespace",
        files: &[
            (
                "Suit.php",
                "<?php\nnamespace App\\Models;\nclass Suit {\n  const GOLD = 'g';\n  public static $all = [];\n  public static function make(): self { return new self; }\n  public function go(): void {}\n  public function index() {}\n}\n",
            ),
            (
                "alias.php",
                "<?php\nnamespace App\\Http;\nuse Vendor\\Cards\\Suit as VSuit;\nuse App\\Models\\Suit as Mine;\nuse App\\Models;\necho VSuit::GOLD; // v-const\necho Mine::GOLD; // own-const\n$r = [VSuit::class, 'index']; // v-ref\necho Models\\Suit::GOLD; // rel-const\nfunction q(?VSuit $s) { $s->go(); } // v-param\nfunction r(?Mine $t) { $t->go(); } // own-param\n",
            ),
            (
                "same.php",
                "<?php\nnamespace App\\Models;\necho \\Vendor\\Suit::GOLD; // fq-const\necho \\Vendor\\Suit::$all; // fq-static\n\\Vendor\\Suit::make()->go(); // fq-make\n$r = [\\Vendor\\Suit::class, 'index']; // fq-ref\nfunction s(?\\Vendor\\Suit $t) { $t->go(); } // fq-param\n$z = new \\Vendor\\Suit; // fq-new\n",
            ),
            (
                "vendor.php",
                "<?php\nnamespace App\\Http;\nuse Vendor\\Cards\\{Suit, Deck};\necho Suit::GOLD; // group-vendor\nfunction t(Suit $s) {} // vendor-type\necho \\App\\Models\\Suit::GOLD; // fq-own\n\\App\\Models\\Suit::make(); // fq-own-make\n",
            ),
            (
                "group.php",
                "<?php\nnamespace App\\Http;\nuse App\\Models\\{Song, Suit};\nSuit::make()->go(); // group-own\n",
            ),
            (
                "group2.php",
                "<?php\nnamespace App\\Http;\nuse App\\{Models\\Suit, Song};\nSuit::make(); // group-nested\n",
            ),
        ],
        checks: &[
            Not("Suit.GOLD", "// v-const", ""),
            Has("Suit.GOLD", "// own-const", "exact"),
            Has("Suit.GOLD", "// rel-const", "exact"),
            Not("Suit.index", "// v-ref", ""),
            Not("Suit.go", "// v-param", ""),
            Has("Suit.go", "// own-param", "exact"),
            Not("Suit.GOLD", "// fq-const", ""),
            Not("Suit.all", "// fq-static", ""),
            Not("Suit.make", "// fq-make", ""),
            Not("Suit.go", "// fq-make", "exact"),
            Not("Suit.index", "// fq-ref", ""),
            Not("Suit.go", "// fq-param", ""),
            Not("Suit.GOLD", "// group-vendor", ""),
            Has("Suit.GOLD", "// fq-own", "exact"),
            Has("Suit.make", "// fq-own-make", "exact"),
            Has("Suit.make", "// group-own", "exact"),
            Has("Suit.go", "// group-own", "exact"),
            Has("Suit.make", "// group-nested", "exact"),
            Not("Suit", "// v-const", ""),
            Not("Suit", "// v-param", ""),
            Not("Suit", "// fq-const", ""),
            Not("Suit", "// fq-new", ""),
            Not("Suit", "// vendor-type", ""),
            Has("Suit", "// own-const", "exact"),
            Has("Suit", "// fq-own", "exact"),
            Has("Suit", "// group-own", "exact"),
        ],
    },
    // A value of `A|B` may be either.
    Case {
        lang: "php-union-of-two-classes",
        files: &[(
            "a.php",
            "<?php\nnamespace App;\nclass One { public function go() {} }\nclass Two { public function go() {} }\nclass U {\n  private One|Two $q;\n  public function f(One|Two $x, ?One $n) {\n    $x->go(); // param\n    $this->q->go(); // prop\n    $n->go(); // sole\n    $h = function (One|Two|null $z) { $z->go(); }; // closure\n  }\n}\n",
        )],
        checks: &[
            Has("One.go", "// param", "probable: one of One | Two"),
            Has("One.go", "// prop", "probable: one of One | Two"),
            Has("One.go", "// closure", "probable: one of One | Two"),
            Has("Two.go", "// param", "probable: one of One | Two"),
            Has("Two.go", "// prop", "probable: one of One | Two"),
            Has("Two.go", "// closure", "probable: one of One | Two"),
            Has("One.go", "// sole", "exact"),
            Not("Two.go", "// sole", ""),
        ],
    },
    // A constant is the named class's own: only `static::` may read a subclass's.
    Case {
        lang: "php-overridden-constant",
        files: &[(
            "a.php",
            "<?php\nclass Base {\n  const L = 1;\n  function d() { return static::L; } // dynamic\n}\nclass Kid extends Base { const L = 2; }\nclass Plain extends Base {}\necho Kid::L; // kid\necho Base::L; // base\necho Plain::L; // plain\n",
        )],
        checks: &[
            Has("Base.L", "// base", "exact"),
            Has("Base.L", "// plain", "hierarchy"),
            Not("Base.L", "// kid", ""),
            Has("Kid.L", "// kid", "exact"),
            Not("Kid.L", "// base", ""),
            Has("Kid.L", "// dynamic", "hierarchy"),
        ],
    },
    Case {
        lang: "ruby",
        files: &[(
            "app.rb",
            r#"class Base
  def save(n)
  end

  def flush
    save(13)
  end
end

class Sub < Base
  def go
    save(10)
    self.save(11)
  end
end
"#,
        )],
        checks: &[
            Has("Base.save", "save(13)", "Base"),
            Has("Base.save", "save(10)", "Sub"),
            Has("Base.save", "self.save(11)", "Sub"),
        ],
    },
    // A constant is looked up in the modules around it and is not dispatched.
    Case {
        lang: "ruby-constant-of-the-named-class",
        files: &[(
            "c.rb",
            "module Outer\n  SEP = ','\n  class Base\n    LIMIT = 10\n    def sep; SEP; end # outer-const\n    def dyn; self.class::LIMIT; end # dynamic\n  end\n  class Kid < Base\n    LIMIT = 20\n    def l; LIMIT; end # kid-bare\n  end\n  class User\n    def w; Kid::LIMIT; end # kid-scoped\n    def v; Base::LIMIT; end # base-scoped\n  end\nend\n",
        )],
        checks: &[
            Has("Outer.SEP", "# outer-const", "exact"),
            Not("Base.LIMIT", "# kid-bare", ""),
            Not("Base.LIMIT", "# kid-scoped", ""),
            Has("Base.LIMIT", "# base-scoped", "exact"),
            Has("Kid.LIMIT", "# kid-bare", "exact"),
            Has("Kid.LIMIT", "# kid-scoped", "exact"),
            Not("Kid.LIMIT", "# base-scoped", ""),
            Has("Kid.LIMIT", "# dynamic", "hierarchy"),
            NoOut("Outer.SEP", "global."),
        ],
    },
    // `B::Sub < B::Thing` inherits nothing from `A::Thing`.
    Case {
        lang: "ruby-superclass-of-another-module",
        files: &[(
            "ns.rb",
            "module A\n  class Thing\n    def go; end\n  end\nend\nmodule B\n  class Thing\n    def go; end\n  end\nend\nclass B::Sub < B::Thing\n  def u; go; end # sub-use\nend\nclass A::Sib < A::Thing\n  def u; go; end # sib-use\nend\nmodule A\n  module Mix\n    def mx; end\n  end\nend\nmodule B\n  module Mix\n    def mx; end\n  end\n  class Own\n    include A::Mix\n    def v; mx; end # mix-use\n  end\nend\n",
        )],
        checks: &[
            Not("A::Thing.go", "# sub-use", ""),
            Has("B::Thing.go", "# sub-use", "hierarchy"),
            Has("A::Thing.go", "# sib-use", "hierarchy"),
            Has("A::Mix.mx", "# mix-use", "hierarchy"),
            Not("B::Mix.mx", "# mix-use", ""),
            NoOut("B::Thing.go", "global."),
        ],
    },
    // A named capture is a local, a class without a name has its own `self`, a class's block may.
    Case {
        lang: "ruby-bare-word-of-another-self",
        files: &[(
            "m.rb",
            "class Setting\n  def title; end\n  def go\n    data = Struct.new(:title) do\n      def show; title; end # struct\n    end\n    Class.new { def y; title; end } # anonymous\n    Foo.configure { title } # dsl\n    Thread.new { title } # thread\n    [1].each { title } # each\n    title # before\n    /(?<title>x)/ =~ \"x\"\n    title # captured\n  end\nend\n",
        )],
        checks: &[
            Not("Setting.title", "# struct", "exact"),
            Not("Setting.title", "# anonymous", "exact"),
            Has("Setting.title", "# dsl", "probable"),
            Has("Setting.title", "# thread", "exact"),
            Has("Setting.title", "# each", "exact"),
            Has("Setting.title", "# before", "exact"),
            Not("Setting.title", "# captured", ""),
        ],
    },
    // A same-named type of another package is neither a relative nor the receiver asked about.
    Case {
        lang: "cs-twin-base-of-another-namespace",
        files: &[
            (
                "Alpha/Order.cs",
                "namespace Alpha;\npublic interface Saver { void Next(); }\npublic class Order : Saver {\n    public void Next() { } // alpha-def\n}\n",
            ),
            (
                "Gamma/Order.cs",
                "namespace Gamma;\npublic class Order : Alpha.Saver {\n    public void Next() {\n        void Next() { } // local-def\n    }\n    public Item Load() => null;\n}\npublic class Item : Order { }\n",
            ),
            (
                "App/Use.cs",
                "using GOrder = Gamma.Order;\nnamespace App;\npublic class Use {\n    public object any;\n    public void Go(Alpha.Order a, GOrder g) {\n        a.Next(); // on-alpha\n        g.Next(); // on-gamma\n        ((Alpha.Order)any).Next(); // cast-alpha\n        ((Gamma.Order)any).Next(); // cast-gamma\n        g.Load().Next(); // on-item\n    }\n}\n",
            ),
        ],
        checks: &[
            NoOut("Gamma.Order.Next", "Alpha/Order.cs:4"),
            Has("Gamma.Order.Next", "// on-gamma", "exact"),
            Has("Gamma.Order.Next", "// cast-gamma", "exact"),
            Has("Gamma.Order.Next", "// on-item", "exact"),
            Not("Gamma.Order.Next", "// on-alpha", ""),
            Not("Gamma.Order.Next", "// cast-alpha", ""),
            Has("Alpha.Order.Next", "// cast-alpha", "exact"),
            Not("Alpha.Order.Next", "// cast-gamma", ""),
            NoOut("Gamma.Item.Next", "Gamma/Order.cs:4"),
        ],
    },
    Case {
        lang: "java-twin-base-of-another-package",
        files: &[
            (
                "alpha/Repo.java",
                "package alpha;\npublic class Repo {\n    public int save() { return 0; } // alpha-def\n}\n",
            ),
            (
                "alpha/Item.java",
                "package alpha;\npublic class Item extends Repo {\n    public int save() { return 1; }\n}\n",
            ),
            (
                "beta/Item.java",
                "package beta;\npublic class Item {\n    public int save() { return 2; } // beta-def\n}\n",
            ),
            (
                "beta/Repo.java",
                "package beta;\npublic class Repo extends Item {\n}\n",
            ),
            (
                "app/Use.java",
                "package app;\npublic class Use {\n    beta.Repo b;\n    beta.Item bi;\n    alpha.Repo a;\n    void go(Object any, boolean c) {\n        b.save(); // on-beta-repo\n        bi.save(); // on-beta-item\n        a.save(); // on-alpha-repo\n        ((alpha.Repo) any).save(); // cast-alpha\n        ((beta.Repo) any).save(); // cast-beta\n        (c ? ((alpha.Repo) any) : ((alpha.Repo) any)).save(); // either-alpha\n    }\n}\n",
            ),
        ],
        checks: &[
            NoOut("alpha.Repo.save", "beta/Item.java"),
            NoOut("beta.Repo.save", "alpha/"),
            Has("alpha.Repo.save", "// on-alpha-repo", "exact"),
            Has("alpha.Repo.save", "// cast-alpha", "exact"),
            Has("alpha.Repo.save", "// either-alpha", "exact"),
            Not("alpha.Repo.save", "// on-beta-repo", ""),
            Not("alpha.Repo.save", "// on-beta-item", ""),
            Not("alpha.Repo.save", "// cast-beta", ""),
            Has("beta.Repo.save", "// cast-beta", "exact"),
            Not("alpha.Item.save", "// on-beta-item", ""),
            Not("beta.Item.save", "// on-alpha-repo", ""),
        ],
    },
    // `Foo.Builder` and `Bar.Builder` of one package are two types.
    Case {
        lang: "java-nested-twins-of-one-package",
        files: &[
            (
                "a/Foo.java",
                "package a;\npublic class Foo {\n    public static Builder builder() { return new Builder(); }\n    public static class Builder {\n        public Builder name(String n) { return this; }\n        public Foo build() { return new Foo(); } // foo-def\n    }\n}\n",
            ),
            (
                "a/Bar.java",
                "package a;\npublic class Bar {\n    public static Builder builder() { return new Builder(); }\n    public static class Builder {\n        public Builder name(String n) { return this; }\n        public Bar build() { return new Bar(); } // bar-def\n    }\n}\n",
            ),
            (
                "a/SubFoo.java",
                "package a;\npublic class SubFoo extends Foo {\n    Foo inherited(Builder b) {\n        return b.build(); // inherited-foo\n    }\n}\n",
            ),
            (
                "app/Use.java",
                "package app;\nimport a.Bar;\nimport a.Foo;\nimport a.Bar.Builder;\npublic class Use {\n    void go(Foo.Builder f, Builder b) {\n        f.build(); // on-foo\n        b.build(); // on-bar\n        Foo.builder().name(\"x\").build(); // chain-foo\n        Bar.builder().name(\"x\").build(); // chain-bar\n        new Foo.Builder().build(); // new-foo\n    }\n}\n",
            ),
        ],
        checks: &[
            NoOut("Foo.Builder.build", "bar-def"),
            NoOut("Bar.Builder.build", "foo-def"),
            Has("Foo.Builder.build", "// inherited-foo", "exact"),
            Not("Bar.Builder.build", "// inherited-foo", ""),
            Has("Foo.Builder.build", "// on-foo", "exact"),
            Not("Bar.Builder.build", "// on-foo", ""),
            Has("Foo.Builder.build", "// chain-foo", "exact"),
            Not("Bar.Builder.build", "// chain-foo", ""),
            Has("Foo.Builder.build", "// new-foo", "exact"),
            Not("Bar.Builder.build", "// new-foo", ""),
            Has("Bar.Builder.build", "// on-bar", "exact"),
            Not("Foo.Builder.build", "// on-bar", ""),
            Has("Bar.Builder.build", "// chain-bar", "exact"),
            Not("Foo.Builder.build", "// chain-bar", ""),
        ],
    },
    // JLS 8.5, 6.6: a private member type and another package's package-private one are not
    // inherited.
    Case {
        lang: "java-member-type-not-inherited",
        files: &[
            (
                "a/Foo.java",
                "package a;\npublic class Foo { private static class Entry { void go() {} } static class Pkg { void go() {} } }\n",
            ),
            (
                "c/U.java",
                "package c;\nimport a.Foo;\nimport b.Entry;\nimport b.Pkg;\nclass U extends Foo { void z(Entry e) { e.go(); } // priv-imp\n void p(Pkg e) { e.go(); } // pkgpriv-imp\n}\n",
            ),
            (
                "b/Entry.java",
                "package b;\npublic class Entry { public void go() {} }\n",
            ),
            (
                "b/Pkg.java",
                "package b;\npublic class Pkg { public void go() {} }\n",
            ),
        ],
        checks: &[
            Not("Foo.Entry.go", "// priv-imp", ""),
            Has("b.Entry.go", "// priv-imp", "exact"),
            Not("Foo.Pkg.go", "// pkgpriv-imp", ""),
            Has("b.Pkg.go", "// pkgpriv-imp", "exact"),
        ],
    },
    // A private member type hides nothing from a subclass, inside its own class it does.
    Case {
        lang: "java-private-member-type",
        files: &[
            (
                "a/Node.java",
                "package a;\npublic class Node { void go() {} }\n",
            ),
            (
                "a/Foo.java",
                "package a;\npublic class Foo {\n  private static class Node { void go() {} }\n  void x(Node n) { n.go(); } // in-foo\n}\n",
            ),
            (
                "a/Sub.java",
                "package a;\npublic class Sub extends Foo {\n  void y(Node n) { n.go(); } // in-sub\n}\n",
            ),
        ],
        checks: &[
            Has("Foo.Node.go", "// in-foo", "exact"),
            Not("Foo.Node.go", "// in-sub", ""),
            Has("a.Node.go", "// in-sub", "exact"),
            Not("a.Node.go", "// in-foo", ""),
        ],
    },
    // Two classes `Base`: each class inherits from the one its own file means.
    Case {
        lang: "java-member-type-of-a-twin-base",
        files: &[
            (
                "a/Builder.java",
                "package a;\npublic class Builder { public void build() {} }\n",
            ),
            ("a/Base.java", "package a;\npublic class Base { }\n"),
            (
                "a/Foo.java",
                "package a;\npublic class Foo extends Base {\n  void y(Builder b) { b.build(); } // in-a\n}\n",
            ),
            (
                "b/Base.java",
                "package b;\npublic class Base { public static class Builder { public void build() {} } }\n",
            ),
            (
                "b/Bar.java",
                "package b;\npublic class Bar extends Base {\n  void y(Builder b) { b.build(); } // in-b\n}\n",
            ),
        ],
        checks: &[
            Has("a.Builder.build", "// in-a", "exact"),
            Not("b.Base.Builder.build", "// in-a", ""),
            Has("b.Base.Builder.build", "// in-b", "exact"),
        ],
    },
    // `Mid` names neither the member nor its type: its file is read for what it extends.
    Case {
        lang: "java-member-type-through-an-unread-class",
        files: &[
            (
                "a/Builder.java",
                "package a;\npublic class Builder { public void build() {} }\n",
            ),
            (
                "a/Foo.java",
                "package a;\npublic class Foo { public static class Builder { public void build() {} } }\n",
            ),
            (
                "a/Leaf.java",
                "package a;\npublic class Leaf extends Mid {\n  void y(Builder b) { b.build(); } // in-leaf\n}\n",
            ),
            (
                "a/Mid.java",
                "package a;\npublic class Mid extends Foo { }\n",
            ),
        ],
        checks: &[
            Has("Foo.Builder.build", "// in-leaf", "exact"),
            Not("a.Builder.build", "// in-leaf", ""),
        ],
    },
    // A member type named through a subclass, by its qualifier and by an import.
    Case {
        lang: "java-member-type-through-a-subclass",
        files: &[
            (
                "a/Bar.java",
                "package a;\npublic class Bar { public static class Builder { public void build() {} } }\n",
            ),
            (
                "a/Foo.java",
                "package a;\npublic class Foo { public static class Builder { public void build() {} } }\n",
            ),
            (
                "a/Sub.java",
                "package a;\npublic class Sub extends Foo { }\n",
            ),
            (
                "a/Same.java",
                "package a;\npublic class Same {\n  void y(Sub.Builder b) { b.build(); } // same-pkg-sub\n}\n",
            ),
            (
                "c/Use.java",
                "package c;\nimport a.Sub;\npublic class Use {\n  void y(Sub.Builder b) { b.build(); } // via-sub\n  void z(a.Sub.Builder b) { b.build(); } // fq-sub\n  void w() { new Sub.Builder().build(); } // new-sub\n}\n",
            ),
            (
                "c/Leaf.java",
                "package c;\nimport a.Sub;\npublic class Leaf extends Sub {\n  void y(Builder b) { b.build(); } // in-leaf\n}\n",
            ),
            (
                "c/St.java",
                "package c;\nimport static a.Sub.Builder;\npublic class St {\n  void y(Builder b) { b.build(); } // static-sub\n}\n",
            ),
        ],
        checks: &[
            Has("Foo.Builder.build", "// same-pkg-sub", "exact"),
            Not("Bar.Builder.build", "// same-pkg-sub", ""),
            Has("Foo.Builder.build", "// via-sub", "exact"),
            Not("Bar.Builder.build", "// via-sub", ""),
            Has("Foo.Builder.build", "// fq-sub", "exact"),
            Not("Bar.Builder.build", "// fq-sub", ""),
            Has("Foo.Builder.build", "// new-sub", "exact"),
            Not("Bar.Builder.build", "// new-sub", ""),
            Has("Foo.Builder.build", "// in-leaf", "exact"),
            Not("Bar.Builder.build", "// in-leaf", ""),
            Has("Foo.Builder.build", "// static-sub", "exact"),
            Not("Bar.Builder.build", "// static-sub", ""),
        ],
    },
    // JLS 8.1.4: a header is outside its class, whose member type `Item` it does not mean; a field
    // is inside.
    Case {
        lang: "java-header-is-outside-the-class",
        files: &[
            (
                "a/Order.java",
                "package a;\npublic class Order extends Item {\n  public void save() {} // order-save\n  static class Item { public void save() {} }\n  static void s(Item i) { i.save(); } // inner-item\n}\n",
            ),
            (
                "a/Item.java",
                "package a;\npublic class Item { public void save() {} }\n",
            ),
        ],
        checks: &[
            Def("a.Item.save", "a/Order.java:3"),
            NoOut("Order.Item.save", "order-save"),
            Has("Order.Item.save", "// inner-item", "exact"),
            Not("a.Item.save", "// inner-item", ""),
        ],
    },
    // An interface's field of its member type, inherited types of enums and anonymous classes.
    Case {
        lang: "java-member-type-of-an-interface",
        files: &[
            (
                "a/Abs.java",
                "package a;\npublic abstract class Abs<T> implements Api<T> { }\n",
            ),
            (
                "a/Impl.java",
                "package a;\npublic class Impl extends Abs<String> {\n  void y(Opts o) { o.set(); } // impl-opts\n  void z() { DEF.set(); } // const\n  Object an = new Abs<Integer>() { void k(Opts o) { o.set(); } }; // anon-inside\n}\n",
            ),
            (
                "a/Other.java",
                "package a;\npublic class Other { public static class Opts { public void set() {} } }\n",
            ),
            (
                "a/Api.java",
                "package a;\npublic interface Api<T> { class Opts { public void set() {} } Opts DEF = new Opts(); }\n",
            ),
            (
                "c/Direct.java",
                "package c;\nimport a.Api;\nclass Direct implements Api<String> {\n  void k(Opts o) { o.set(); } // direct\n}\n",
            ),
            (
                "c/En.java",
                "package c;\nimport a.Api;\nenum En implements Api<String> {\n  A { void k(Opts o) { o.set(); } // enum-body\n  },\n  B(new Opts()) { };\n  En(Opts... o) {}\n  En() {}\n}\n",
            ),
            (
                "c/Anon.java",
                "package c;\nimport a.*;\nclass Anon {\n  Object x = new Abs<String>() {\n    void k(Opts o) { o.set(); } // anon\n  };\n  void z() { Api.DEF.set(); } // api-const\n}\n",
            ),
        ],
        checks: &[
            Has("Api.Opts.set", "// impl-opts", "exact"),
            Not("Other.Opts.set", "// impl-opts", ""),
            Has("Api.Opts.set", "// const", "exact"),
            Not("Other.Opts.set", "// const", ""),
            Has("Api.Opts.set", "// anon-inside", "exact"),
            Not("Other.Opts.set", "// anon-inside", ""),
            Has("Api.Opts.set", "// direct", "exact"),
            Not("Other.Opts.set", "// direct", ""),
            Has("Api.Opts.set", "// enum-body", "exact"),
            Not("Other.Opts.set", "// enum-body", ""),
            Has("Api.Opts.set", "// anon", "exact"),
            Not("Other.Opts.set", "// anon", ""),
            Has("Api.Opts.set", "// api-const", "exact"),
            Not("Other.Opts.set", "// api-const", ""),
        ],
    },
    // JLS 7.5.1: `import a.Entry` is no member type of a class of `a`; `Map.Entry` is not `Foo.Entry`.
    Case {
        lang: "java-imports-name-no-member-type",
        files: &[
            (
                "a/Foo.java",
                "package a;\npublic class Foo { public static class Entry { public void go() {} } }\n",
            ),
            (
                "c/W.java",
                "package c;\nimport a.*;\nclass W { void z(Map.Entry e) { e.go(); } // map-entry\n}\n",
            ),
            (
                "c/V.java",
                "package c;\nimport a.Entry;\nclass V { void z(Entry e) { e.go(); } // a-entry-generated\n}\n",
            ),
            (
                "b/Bar.java",
                "package b;\npublic class Bar { public static class Entry { public void go() {} } }\n",
            ),
        ],
        checks: &[
            Not("Foo.Entry.go", "// map-entry", ""),
            Not("Foo.Entry.go", "// a-entry-generated", ""),
        ],
    },
    // C# §7.8.2: a namespace's `using` is its own; the next namespace of the file reads on to the
    // global type.
    Case {
        lang: "cs-using-of-one-namespace-block",
        files: &[
            (
                "App.csproj",
                "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><TargetFramework>net10.0</TargetFramework><OutputType>Library</OutputType></PropertyGroup></Project>\n",
            ),
            (
                "Two.cs",
                "namespace One {\n  using Alpha;\n  class A { void Run(Repo x) { x.Save(); } // one-alpha\n  }\n}\nnamespace Two {\n  class B { void Run(Repo x) { x.Save(); } // two-global\n  }\n}\n",
            ),
            (
                "G.cs",
                "public class Repo { public virtual void Save() {} }\n",
            ),
            (
                "Repo.cs",
                "namespace Alpha { public class Repo { public virtual void Save() {} } }\n",
            ),
        ],
        checks: &[
            Has("Alpha.Repo.Save", "// one-alpha", "exact"),
            Not("Alpha.Repo.Save", "// two-global", ""),
            Has("global.Repo.Save", "// two-global", "exact"),
        ],
    },
    // A `global using` opens `Alpha`; the global `Repo` is another project's, so nothing tells.
    Case {
        lang: "cs-global-using",
        files: &[
            (
                "tools/T.csproj",
                "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><TargetFramework>net10.0</TargetFramework><OutputType>Library</OutputType></PropertyGroup></Project>\n",
            ),
            (
                "tools/Program.cs",
                "public class Repo { public virtual void Save() {} }\n",
            ),
            (
                "src/App.csproj",
                "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><TargetFramework>net10.0</TargetFramework><OutputType>Library</OutputType></PropertyGroup></Project>\n",
            ),
            (
                "src/Svc.cs",
                "namespace Top {\n  class Svc { void Run(Repo x) { x.Save(); } // global-using\n  }\n}\n",
            ),
            ("src/Usings.cs", "global using Alpha;\n"),
            (
                "src/Repo.cs",
                "namespace Alpha { public class Repo { public virtual void Save() {} } }\n",
            ),
        ],
        checks: &[Has("Alpha.Repo.Save", "// global-using", "probable")],
    },
    // `beta.Order`, which the import names, is read though only `alpha.Order` was: the chain goes
    // on through what its method returns.
    Case {
        lang: "java-import-of-an-unread-twin",
        files: &[
            (
                "alpha/Item.java",
                "package alpha;\npublic class Item {\n    public Repo load(Item p0) { return null; }\n}\n",
            ),
            (
                "alpha/Repo.java",
                "package alpha;\npublic class Repo {\n}\n",
            ),
            (
                "alpha/Order.java",
                "package alpha;\npublic class Order {\n    public Item order;\n    public Item item;\n    public Item get() { return order; }\n}\n",
            ),
            (
                "beta/Order.java",
                "package beta;\npublic class Order extends alpha.Repo {\n    public static alpha.Order find() { return null; }\n    public alpha.Order inst() { return null; }\n}\n",
            ),
            (
                "app/User1.java",
                "import beta.Order;\nimport alpha.Item;\npublic class User1 {\n    public void run2(Order p) {\n        Order.find().order.load(new Item()); // static-order\n        Order.find().item.load(new Item()); // static-item\n        Order.find().get().load(new Item()); // static-get\n        p.inst().order.load(new Item()); // inst-order\n        alpha.Order o = Order.find();\n        o.order.load(new Item()); // local-order\n    }\n}\n",
            ),
        ],
        checks: &[
            Has("alpha.Item.load", "// static-order", "exact"),
            Has("alpha.Item.load", "// static-item", "exact"),
            Has("alpha.Item.load", "// static-get", "exact"),
            Has("alpha.Item.load", "// inst-order", "exact"),
            Has("alpha.Item.load", "// local-order", "exact"),
        ],
    },
    // A method group of a value whose class inherits the method, and one it overrides.
    Case {
        lang: "cs-method-group-of-a-subclass",
        files: &[
            (
                "Order.cs",
                "namespace Alpha;\npublic class Order {\n    public virtual void Load() {}\n}\n",
            ),
            (
                "Repo.cs",
                "namespace Alpha;\npublic class Repo : Order {}\n",
            ),
            (
                "Own.cs",
                "namespace Alpha;\npublic class Own : Order {\n    public new void Load() {}\n}\n",
            ),
            (
                "Use.cs",
                "using System;\nusing ARepo = Alpha.Repo;\nclass Use {\n    void Go(Alpha.Repo p, ARepo q, Alpha.Own o) {\n        Action a = p.Load; // sub\n        Run(q.Load); // alias\n        Action b = o.Load; // hidden\n    }\n    void Run(Action a) {}\n}\n",
            ),
        ],
        checks: &[
            Has("Alpha.Order.Load", "// sub", "exact"),
            Has("Alpha.Order.Load", "// alias", "exact"),
            Has("Alpha.Order.Load", "// hidden", "hierarchy"),
        ],
    },
    // A parameter's type written by an alias of its file takes a subclass of the type it names.
    Case {
        lang: "cs-parameter-type-by-alias",
        files: &[
            (
                "Item.cs",
                "namespace Alpha;\npublic class Item {\n    public static Repo Next(Item p) => null;\n}\npublic class Repo : Item {}\n",
            ),
            (
                "Repo.cs",
                "using ARepo = Alpha.Repo;\nnamespace Beta {\n    public class Repo : Alpha.Item {\n        public virtual int Next(ARepo p) => 0;\n    }\n    public class Item : Alpha.Repo {}\n}\n",
            ),
            (
                "Use.cs",
                "class Use {\n    void Go(Beta.Item p, Beta.Repo r) {\n        r.Next(p); // by-alias\n    }\n}\n",
            ),
        ],
        checks: &[Has("Beta.Repo.Next", "// by-alias", "exact")],
    },
    // JLS 3.10: `3.0` is a `double`, `5L` a `long`: they box to a `Double`, a `Long`.
    Case {
        lang: "java-literal-widths",
        files: &[
            (
                "p/A.java",
                "package p;\nclass A {\n    void real(Double d) {}\n    void whole(Long l) {}\n    void tag(java.lang.constant.Constable c) {}\n}\nclass B extends A {}\n",
            ),
            (
                "p/U.java",
                "package p;\nclass U {\n    void go(B b) {\n        b.real(3.0); // real\n        b.whole(5L); // whole\n        b.tag(1); // tag\n    }\n}\n",
            ),
        ],
        checks: &[
            Has("A.real", "// real", "exact"),
            Has("A.whole", "// whole", "exact"),
            Has("A.tag", "// tag", "exact"),
        ],
    },
    // A class of the repository that extends a library class may be any library interface.
    Case {
        lang: "java-library-supertypes-of-an-argument",
        files: &[
            (
                "p/A.java",
                "package p;\nimport java.util.*;\nclass A {\n    void all(List<String> l) {}\n    void text(String s) {}\n}\nclass B extends A {\n    void text(Names n) {}\n}\nclass Names extends ArrayList<String> {}\n",
            ),
            (
                "p/U.java",
                "package p;\nclass U {\n    void go(B b) {\n        b.all(new Names()); // all\n        b.text(new Names()); // names\n    }\n}\n",
            ),
        ],
        checks: &[
            Has("A.all", "// all", "exact"),
            Not("A.text", "// names", ""),
        ],
    },
    // JLS 6.3: a local class is seen in its method only, and is no member of the class around it.
    Case {
        lang: "java-local-class",
        files: &[
            (
                "p/Node.java",
                "package p;\nclass Node {\n    void go() {}\n}\n",
            ),
            (
                "p/Loc.java",
                "package p;\nclass Loc {\n    void a() {\n        Node early = null;\n        early.go(); // early\n        class Node { void go() {} }\n        new Node().go(); // local\n    }\n    void b(Node n) {\n        n.go(); // package\n    }\n}\n",
            ),
        ],
        checks: &[
            Has("p.Node.go", "// package", "exact"),
            Has("p.Node.go", "// early", "exact"),
            Not("p.Node.go", "// local", ""),
            Has("Loc.Node.go", "// local", "exact"),
            Not("Loc.Node.go", "// package", ""),
        ],
    },
    // `e.Fake`, a file of its own, is read though the repository's other `Fake`s are nested ones.
    Case {
        lang: "java-top-level-type-beside-nested-twins",
        files: &[
            (
                "m/Op.java",
                "package m;\npublic interface Op {\n    String getName();\n}\n",
            ),
            (
                "m/Meta.java",
                "package m;\npublic interface Meta extends Op {}\n",
            ),
            (
                "e/Fake.java",
                "package e;\npublic class Fake extends Abs {}\n",
            ),
            (
                "e/Abs.java",
                "package e;\npublic class Abs {\n    public m.Op getMetadata() { return null; }\n}\n",
            ),
            (
                "e/T1.java",
                "package e;\nclass T1 {\n    static class Fake {\n        m.Meta getMetadata() { return null; }\n    }\n    void q(Fake f) {\n        f.getMetadata().getName(); // nested\n    }\n}\n",
            ),
            (
                "e/T2.java",
                "package e;\nclass T2 {\n    static class Fake {\n        m.Meta getMetadata() { return null; }\n    }\n}\n",
            ),
            (
                "g/Gc.java",
                "package g;\nimport e.*;\nclass Gc {\n    void a(Fake f) {\n        f.getMetadata().getName(); // star\n    }\n}\n",
            ),
            (
                "g/Gi.java",
                "package g;\nimport e.Fake;\nclass Gi {\n    void a(Fake f) {\n        f.getMetadata().getName(); // import\n    }\n}\n",
            ),
        ],
        checks: &[
            Has("Op.getName", "// star", "exact"),
            Has("Op.getName", "// import", "exact"),
        ],
    },
    // A Kotlin package whose directories leave out its start.
    Case {
        lang: "kt-package-in-a-short-directory",
        files: &[
            (
                "src/a/Foo.kt",
                "package com.acme.a\n\nopen class Foo {\n    class Builder {\n        fun build() {}\n    }\n}\n",
            ),
            (
                "src/com/acme/b/Mid.java",
                "package com.acme.b;\npublic class Mid extends com.acme.a.Foo {}\n",
            ),
            (
                "src/com/acme/c/Builder.java",
                "package com.acme.c;\npublic class Builder {\n    public void build() {}\n}\n",
            ),
            (
                "src/com/acme/c/Leaf.java",
                "package com.acme.c;\nclass Leaf extends com.acme.b.Mid {\n    void y(Builder b) {\n        b.build(); // inherited\n    }\n}\n",
            ),
        ],
        checks: &[Not("com.acme.c.Builder.build", "// inherited", "")],
    },
    // §15.2.3: a type parameter hides the types of its name.
    Case {
        lang: "cs-type-parameter-named-as-a-type",
        files: &[
            (
                "A.cs",
                "namespace Alpha;\npublic class Thing {\n    public void Save() {}\n}\n",
            ),
            (
                "B.cs",
                "namespace Beta;\npublic class Thing {\n    public void Save() {}\n}\n",
            ),
            (
                "U.cs",
                "namespace Alpha;\nclass Gx<Thing> where Thing : Beta.Thing {\n    void R(Thing t) {\n        t.Save(); // parameter\n    }\n}\n",
            ),
        ],
        checks: &[
            Has("Alpha.Thing.Save", "// parameter", "probable"),
            Has("Beta.Thing.Save", "// parameter", "probable"),
        ],
    },
    // A class in the method beside a local class sees its own and its inherited member types first.
    Case {
        lang: "java-local-class-beside-member-types",
        files: &[(
            "app/Main.java",
            "package app;\nclass Base {\n    static class Helper {\n        void run() {}\n    }\n}\nclass Main {\n    void m() {\n        class Helper { void run() {} }\n        class Inner extends Base {\n            void go(Helper h) {\n                h.run(); // inherited\n            }\n        }\n        class Own {\n            class Helper { void run() {} }\n            void go(Helper h) {\n                h.run(); // own\n            }\n        }\n        new Helper().run(); // local\n    }\n}\n",
        )],
        checks: &[
            Has("Base.Helper.run", "// inherited", "exact"),
            Has("Own.Helper.run", "// own", "exact"),
            Has("Main.Helper.run", "// local", "exact"),
            Not("Main.Helper.run", "// inherited", ""),
            Not("Main.Helper.run", "// own", ""),
            Not("Own.Helper.run", "// local", ""),
        ],
    },
    // A method reference on a library's `Client` is none of the repository's class of that name.
    Case {
        lang: "kt-method-reference-on-a-library-type",
        files: &[
            (
                "app/Base.kt",
                "package app\n\nopen class Base {\n    fun fetch() {}\n}\n\nclass Client : Base()\n",
            ),
            (
                "lib/Use.kt",
                "package lib\n\nimport okhttp3.Client\n\nfun go(c: Client) {\n    val f = c::fetch // library\n}\n",
            ),
            (
                "lib/Use2.kt",
                "package lib\n\nimport app.Client\n\nfun go2(c: Client) {\n    val f = c::fetch // ours\n}\n",
            ),
        ],
        checks: &[
            Has("Base.fetch", "// ours", "exact"),
            Not("Base.fetch", "// library", ""),
        ],
    },
    // JLS 8.4.8: the class's method wins over a nearer interface's default.
    Case {
        lang: "java-method-reference-class-before-interface",
        files: &[(
            "app/Root.java",
            "package app;\nclass Root {\n    public void run() {}\n}\nclass Mid extends Root {}\ninterface Runs {\n    default void run() {}\n}\nclass Sub extends Mid implements Runs {}\nclass U {\n    void go(Sub s) {\n        Runnable r = s::run; // group\n    }\n}\n",
        )],
        checks: &[
            Has("Root.run", "// group", "exact"),
            NoOut("Runs.run", "[exact: method ref"),
        ],
    },
    // The parameter `Thing` of `Box<Thing>` hides nothing in the plain `Box` beside it.
    Case {
        lang: "cs-plain-type-beside-its-generic",
        files: &[
            (
                "A.cs",
                "namespace Acme;\npublic class Thing {\n    public void Run() {}\n}\n",
            ),
            (
                "B.cs",
                "namespace Beta;\npublic class Thing {\n    public void Run() {}\n}\n",
            ),
            (
                "Gen.cs",
                "namespace Acme;\nclass Box {\n    void Go(Thing t) {\n        t.Run(); // plain\n    }\n}\nclass Box<Thing> where Thing : new() {}\n",
            ),
        ],
        checks: &[
            Has("Acme.Thing.Run", "// plain", "exact"),
            Not("Beta.Thing.Run", "// plain", ""),
        ],
    },
    // A class declared in a method overrides like any other.
    Case {
        lang: "java-local-class-overrides",
        files: &[
            (
                "a/Base.java",
                "package a;\npublic class Base { public void save() {} }\n",
            ),
            (
                "a/App.java",
                "package a;\nclass App {\n    void run() {\n        class Local extends Base { public void save() {} } // local-def\n        new Local().save();\n    }\n}\n",
            ),
        ],
        checks: &[Def("Base.save", "a/App.java:4")],
    },
    // `new alpha.Base() { .. }` in a package with a `Base` of its own.
    Case {
        lang: "java-anonymous-of-a-qualified-twin",
        files: &[
            (
                "alpha/Base.java",
                "package alpha;\npublic class Base { public void save() {} }\n",
            ),
            (
                "beta/Base.java",
                "package beta;\npublic class Base { public void save() {} }\n",
            ),
            (
                "beta/App.java",
                "package beta;\nclass App {\n    alpha.Base f = new alpha.Base() {\n        public void save() {}\n    };\n}\n",
            ),
        ],
        checks: &[
            Def("alpha.Base.save", "beta/App.java:4"),
            NoOut("beta.Base.save", "beta/App.java"),
        ],
    },
    // CommonJS passes an import on in forms that are not recorded as exports.
    Case {
        lang: "js-commonjs-barrel-forms",
        files: &[
            (
                "helper.js",
                "class Tool { go() { return 1; } }\nmodule.exports = { Tool };\n",
            ),
            (
                "a.js",
                "const { Tool } = require('./helper');\nconst V = 1;\nmodule.exports.V = V;\nObject.assign(module.exports, { Tool });\n",
            ),
            (
                "b.js",
                "const { Tool } = require('./helper');\nconst V = 1;\nmodule.exports = Object.freeze({ Tool });\nmodule.exports.V = V;\n",
            ),
            (
                "use_a.js",
                "const { Tool } = require('./a');\nnew Tool().go(); // by-assign\n",
            ),
            (
                "use_b.js",
                "const { Tool } = require('./b');\nnew Tool().go(); // by-freeze\n",
            ),
        ],
        checks: &[
            Has("Tool.go", "// by-assign", "exact"),
            Has("Tool.go", "// by-freeze", "exact"),
        ],
    },
    // A namespace's own `using` comes before the global namespace; another project's global type
    // decides nothing.
    Case {
        lang: "cs-global-twin-and-usings",
        files: &[
            (
                "src/App.csproj",
                "<Project Sdk=\"Microsoft.NET.Sdk\"></Project>\n",
            ),
            (
                "tools/Seed.csproj",
                "<Project Sdk=\"Microsoft.NET.Sdk\"></Project>\n",
            ),
            (
                "src/Repo.cs",
                "namespace Alpha { public class Repo { public virtual void Save() {} } }\n",
            ),
            (
                "src/In.cs",
                "namespace App;\nusing Alpha;\nclass In : Repo {\n    public override void Save() {}\n    void Run(Repo x) {\n        x.Save(); // inside\n    }\n}\n",
            ),
            (
                "src/Top.cs",
                "using Alpha;\nnamespace Top {\n    class Svc {\n        void Run(Repo x) {\n            x.Save(); // file-level\n        }\n    }\n}\n",
            ),
            (
                "tools/Program.cs",
                "public class Repo { public virtual void Save() {} }\n",
            ),
        ],
        checks: &[
            Has("Alpha.Repo.Save", "// inside", "exact"),
            Def("Alpha.Repo.Save", "src/In.cs:4"),
            Has("Alpha.Repo.Save", "// file-level", "probable"),
            NoOut("global.Repo.Save", "src/In.cs"),
        ],
    },
    // A struct's qualified interface.
    Case {
        lang: "cs-struct-of-a-qualified-twin",
        files: &[
            (
                "A.cs",
                "namespace Alpha { public interface IRepo { void Save(); } }\n",
            ),
            (
                "B.cs",
                "namespace Beta {\n    public interface IRepo { void Save(); }\n    struct St : Alpha.IRepo {\n        public void Save() {}\n    }\n}\n",
            ),
        ],
        checks: &[
            Def("Alpha.IRepo.Save", "B.cs:4"),
            NoOut("Beta.IRepo.Save", "B.cs:4"),
        ],
    },
    // An alias only the bundler knows may mean any of the twins.
    Case {
        lang: "ts-twin-base-through-a-bundler-alias",
        files: &[
            ("package.json", "{ \"name\": \"app\" }\n"),
            (
                "src/models/base.ts",
                "export class Base { save(): void {} }\n",
            ),
            (
                "src/legacy/base.ts",
                "export class Base { save(): void {} }\n",
            ),
            (
                "src/app/b.ts",
                "import { Base } from '@models/base';\nexport class B extends Base {\n  save(): void {}\n}\n",
            ),
        ],
        checks: &[Def("src/models/base.ts Base.save", "src/app/b.ts:3")],
    },
    // Dart: an import prefix is no path.
    Case {
        lang: "dart-import-prefix-named-as-a-twins-directory",
        files: &[
            ("pubspec.yaml", "name: app\n"),
            ("lib/alpha/base.dart", "class Base { void save() {} }\n"),
            ("lib/beta/base.dart", "class Base { void save() {} }\n"),
            (
                "lib/b.dart",
                "import 'alpha/base.dart' as beta;\nclass B extends beta.Base {\n  @override\n  void save() {}\n}\n",
            ),
        ],
        checks: &[Def("lib/alpha/base.dart Base.save", "lib/b.dart")],
    },
    // A barrel passes on what its modules export, not what they import for themselves.
    Case {
        lang: "ts-twin-base-of-another-module",
        files: &[
            (
                "alpha/order.ts",
                "import { Saver } from './saver.js';\nexport class Order implements Saver {\n  find(): number { return 1; }\n}\n",
            ),
            (
                "alpha/saver.ts",
                "export interface Saver {\n  find(): number;\n}\n",
            ),
            (
                "alpha/item.ts",
                "export class Item {\n  find(): number { return 2; }\n}\n",
            ),
            (
                "alpha/index.ts",
                "export * from './order.js';\nexport * from './item.js';\n",
            ),
            (
                "beta/repo.ts",
                "import { Order } from '../alpha/index.js';\nexport class Repo {\n  keep(p: Order): void {}\n}\n",
            ),
            (
                "beta/order.ts",
                "import { Item } from '../alpha/index.js';\nexport class Order extends Item {}\n",
            ),
            (
                "beta/index.ts",
                "export * from './repo.js';\nexport * from './order.js';\nexport { Item as Thing } from '../alpha/item.js';\n",
            ),
            (
                "app/use.ts",
                "import { Order as BetaOrder, Thing } from '../beta/index.js';\nimport * as Alpha from '../alpha/index.js';\nimport * as Beta from '../beta/index.js';\nexport function go(b: BetaOrder, a: Alpha.Order, any: unknown, c: boolean, t: Thing) {\n  b.find(); // on-beta\n  a.find(); // on-alpha\n  (any as Alpha.Order).find(); // cast-alpha\n  (any as Beta.Order).find(); // cast-beta\n  if (any instanceof Alpha.Order) any.find(); // is-alpha\n  (c ? new Alpha.Order() : a).find(); // either-alpha\n  const list = [new Alpha.Order()];\n  list[0].find(); // listed-alpha\n  t.find(); // on-item\n}\n",
            ),
        ],
        checks: &[
            NoOut("alpha/order.ts Order.find", "alpha/item.ts"),
            NoOut("beta/order.ts Order.find", "alpha/order.ts:3"),
            Has("alpha/order.ts Order.find", "// on-alpha", "exact"),
            Has("alpha/order.ts Order.find", "// cast-alpha", "exact"),
            Has("alpha/order.ts Order.find", "// is-alpha", "exact"),
            Has("alpha/order.ts Order.find", "// either-alpha", "exact"),
            Has("alpha/order.ts Order.find", "// listed-alpha", "exact"),
            Not("alpha/order.ts Order.find", "// on-beta", ""),
            Not("alpha/order.ts Order.find", "// cast-beta", ""),
            Has("Item.find", "// on-beta", ""),
            Has("Item.find", "// on-item", "exact"),
        ],
    },
    // `self.class_name` is no `self.class`; macros in `class << self` and a concern's scope are the class's.
    Case {
        lang: "ruby-class-side-of-macros",
        files: &[(
            "a.rb",
            "class Foo\n  class << self\n    attr_accessor :level\n    delegate :depth, to: :level\n  end\n  def class_name; end\n  def classify(x); end\n  def self.kind; end\n  def a\n    self.class_name # own-name\n    self.classify(1) # own-classify\n    self.class.kind # own-kind\n  end\nend\nmodule Pub\n  extend ActiveSupport::Concern\n  included do\n    scope :live, -> { where(1) }\n  end\nend\nclass Art\n  include Pub\nend\nclass Run\n  def go(m)\n    Foo.level # level\n    Foo.depth # depth\n    Art.live # live\n    m.new\n  end\nend\n",
        )],
        checks: &[
            Has("Foo.class_name", "# own-name", "exact: Foo (this/self)]"),
            Has("Foo.classify", "# own-classify", "exact"),
            Has("Foo.kind", "# own-kind", "exact"),
            Has("Foo.level", "# level", "exact"),
            Has("Foo.depth", "# depth", "exact"),
            Has("Pub.live", "# live", "hierarchy"),
            Has("Art.live", "# live", "exact"),
            NoOut("Foo.new", " x2"),
        ],
    },
    Case {
        lang: "cpp-split",
        files: &[
            (
                "component.h",
                r#"namespace esphome {
class Component {
 public:
  void mark_failed(int code);
};
class PollingComponent : public Component {
 public:
  virtual void update();
};
namespace sensor {
class Sensor {
 public:
  void publish_state(float v);
};
}  // namespace sensor
}  // namespace esphome
"#,
            ),
            (
                "component.cpp",
                r#"#include "component.h"
namespace esphome {
void Component::mark_failed(int code) {}
namespace sensor {
void Sensor::publish_state(float v) {}
}  // namespace sensor
}  // namespace esphome
"#,
            ),
            (
                "adc.h",
                r#"#include "component.h"
namespace esphome {
namespace adc {
class ADCSensor : public sensor::Sensor, public PollingComponent {
 public:
  void setup();
 protected:
  sensor::Sensor *temperature_sensor_{nullptr};
};
}  // namespace adc
}  // namespace esphome
"#,
            ),
            (
                "adc.cpp",
                r#"#include "adc.h"
namespace esphome {
namespace adc {
void ADCSensor::setup() {
  this->mark_failed(1);
  mark_failed(2);
  this->temperature_sensor_->publish_state(3.0f);
  temperature_sensor_->publish_state(4.0f);
}
}  // namespace adc
}  // namespace esphome
"#,
            ),
        ],
        checks: &[
            Has("Component.mark_failed", "this->mark_failed(1)", "ADCSensor"),
            Has("Component.mark_failed", "mark_failed(2)", "ADCSensor"),
            Has("Sensor.publish_state", "publish_state(3.0f)", "Sensor"),
            Has("Sensor.publish_state", "publish_state(4.0f)", "Sensor"),
        ],
    },
    Case {
        lang: "csharp-generic-members",
        files: &[(
            "App.cs",
            r#"class Cipher { public void Save(int n) {} }
class Other { public void Save(int n) {} }
class Provider<TSut> {
    public TSut Sut { get; }
    public T GetDependency<T>() => default;
    public Other Make<T>() => null;
}
class TestBase<T> { protected T Target; }
class CipherTests : TestBase<Cipher> {
    Provider<Cipher> Get() => null;
    void A(Provider<Cipher> sp, Provider<Other> po) {
        sp.Sut.Save(1);
        po.Sut.Save(2);
        var s = sp.Sut;
        s.Save(3);
        Target.Save(4);
        var p = Get();
        p.Sut.Save(5);
        sp.GetDependency<Other>().Save(6);
        sp.Make<Cipher>().Save(7);
    }
}
"#,
        )],
        checks: &[
            Has("Cipher.Save", "sp.Sut.Save(1)", "exact"),
            Has("Cipher.Save", "s.Save(3)", "exact"),
            Has("Cipher.Save", "Target.Save(4)", "exact"),
            Has("Cipher.Save", "p.Sut.Save(5)", "exact"),
            Not("Cipher.Save", "po.Sut.Save(2)", ""),
            Has("Other.Save", "po.Sut.Save(2)", "exact"),
            Has("Other.Save", "Save(6)", "exact"),
            Not("Cipher.Save", "Save(6)", ""),
            Has("Other.Save", "Save(7)", "exact"),
            Not("Cipher.Save", "Save(7)", ""),
        ],
    },
    Case {
        lang: "csharp-generic-factory",
        files: &[(
            "App.cs",
            r#"using System;
using Microsoft.Extensions.DependencyInjection;
class Repo { public void Load(int n) {} }
class Other { public void Load(int n) {} }
class Container { public Other GetService<T>() => null; }
class App {
    void Run(IServiceProvider sp, Container c) {
        sp.GetRequiredService<Repo>().Load(1);
        c.GetService<Repo>().Load(2);
        var r = sp.GetService<Repo>();
        r.Load(3);
    }
}
"#,
        )],
        checks: &[
            Has("Repo.Load", "Load(1)", "exact"),
            Has("Repo.Load", "r.Load(3)", "exact"),
            Has("Other.Load", "Load(2)", "exact"),
            Not("Repo.Load", "Load(2)", ""),
        ],
    },
    Case {
        lang: "csharp-base-nearest",
        files: &[(
            "App.cs",
            r#"class BaseItem { public virtual bool IsSaved(int n) => true; }
class Folder : BaseItem { }
class Video : BaseItem { public override bool IsSaved(int n) => base.IsSaved(1); }
class Artist : Folder { public override bool IsSaved(int n) => base.IsSaved(2); }
class Movie : Video { public override bool IsSaved(int n) => base.IsSaved(3); }
class Other { public bool IsSaved(int n) => true; }
"#,
        )],
        checks: &[
            Has("BaseItem.IsSaved", "base.IsSaved(1)", "exact"),
            Has("BaseItem.IsSaved", "base.IsSaved(2)", "exact"),
            Has("Video.IsSaved", "base.IsSaved(3)", "exact"),
            Not("BaseItem.IsSaved", "base.IsSaved(3)", "exact"),
            Not("Artist.IsSaved", "base.IsSaved", ""),
            Not("Other.IsSaved", "base.IsSaved", ""),
        ],
    },
    Case {
        lang: "vb-mybase",
        files: &[(
            "App.vb",
            r#"Public Class BaseItem
    Public Overridable Function IsSaved(n As Integer) As Boolean
        Return True
    End Function
End Class

Public Class Video
    Inherits BaseItem
    Public Overrides Function IsSaved(n As Integer) As Boolean
        Return MyBase.IsSaved(1)
    End Function
End Class
"#,
        )],
        checks: &[
            Has("BaseItem.IsSaved", "MyBase.IsSaved(1)", "exact"),
            Not("Video.IsSaved", "MyBase.IsSaved(1)", ""),
        ],
    },
    Case {
        lang: "vb-multi-line-lambda",
        files: &[(
            "App.vb",
            r#"Public Class Job
    Private hook As Action = Sub()
                                 Dim early = Step1(1)
                             End Sub
    Public Shared Function Step1(n As Integer) As String
        Return ""
    End Function
    Public Sub Post(a As Action, n As String)
    End Sub
    Public Sub Work()
        Dim a = Sub()
                    Step1(2)
                End Sub
        Post(Sub()
                 Dim f = Function(k As Integer) As String
                             Return Step1(3)
                         End Function
             End Sub, Step1(4))
        Dim w = Step1(5)
    End Sub
    Public Sub After()
        Work()
    End Sub
End Class
"#,
        )],
        checks: &[
            Out("Job.Work", "App.vb:10-20"),
            Out("Job.After", "App.vb:21-23"),
            Has("Job.Step1", "Dim early = Step1(1)", "exact"),
            Has("Job.Step1", "Return Step1(3)", "exact"),
            Has("Job.Step1", "End Sub, Step1(4))", "exact"),
            Has("Job.Step1", "Dim w = Step1(5)", "exact"),
            Has("Job.Post", "Post(Sub()", "exact"),
            Out("Job.Step1", "App.vb:19 in `Job.Work`"),
            NoOut("Job.early", "1 def(s)"),
        ],
    },
    Case {
        lang: "vb-members-after-auto-property",
        files: &[(
            "App.vb",
            r#"Public Class Movie
    Public Property Files As New List(Of String)
    Public AfterNew As String
    Public Property Other As String
    Public Const AfterPlain As Integer = 3
    Public Property Dict() As New Dictionary(Of String, String) From {{"a", "b"}}
    Public Event AfterFrom()
    Public Property Full As String
        <DebuggerHidden>
        Private Get
            Return AfterNew
        End Get
        Set(value As String)
        End Set
    End Property
    Public Property LastOne As New List(Of String)
    Public Enum AfterLast
        One
    End Enum
End Class
"#,
        )],
        checks: &[
            Out("Movie.Files", "App.vb:2 ["),
            Def("Movie.AfterNew", "Public AfterNew As String"),
            Def("Movie.AfterPlain", "AfterPlain"),
            Def("Movie.AfterFrom", "AfterFrom"),
            Out("Movie.Full", "App.vb:8-15 ["),
            Has("Movie.AfterNew", "Return AfterNew", "exact"),
            Def("AfterLast", "type AfterLast"),
        ],
    },
    Case {
        lang: "vb-continued-argument-list",
        files: &[(
            "App.vb",
            r#"Public Class Zml
    Public Shared Function Combine(a As String, Optional b As String = "") As String
        Return a
    End Function
    Sub Run()
        Dim cs = Combine("one", ' the first
            "b")
        cs = Zml.Combine(
            "two")
        If cs = "(" Then cs = Combine("three", _
            Combine("four"))
        Dim doc = <p>an open ( bracket</p>
        Dim last = Combine("five")
        Dim made As New Zml(Combine("six")) With {.Tag = 1}
    End Sub
    Sub After()
    End Sub
End Class
"#,
        )],
        checks: &[
            Has("Zml.Combine", "Dim cs = Combine(\"one\",", "exact"),
            Has("Zml.Combine", "cs = Zml.Combine(", "exact"),
            Has("Zml.Combine", "Combine(\"three\", _", "exact"),
            Has("Zml.Combine", "Combine(\"four\"))", "exact"),
            Has("Zml.Combine", "Combine(\"five\")", "exact"),
            Has("Zml.Combine", "Combine(\"six\")", "exact"),
            Def("Zml.After", "After"),
        ],
    },
    Case {
        lang: "vb-enum-delegate-event",
        files: &[(
            "App.vb",
            r#"Public Enum Level As Byte
    <Description("low")>
    Low
    High = 2
End Enum
Public Class Bus
    Public Delegate Sub Done(ok As Boolean)
    Public Event Fired(level As Level)
    Public Custom Event Closed As EventHandler
        AddHandler(value As EventHandler)
            Dim tmp = value
        End AddHandler
        RemoveHandler(value As EventHandler)
        End RemoveHandler
        RaiseEvent(sender As Object, e As EventArgs)
        End RaiseEvent
    End Event
    Public Sub Go(d As Done)
        RaiseEvent Fired(Level.High)
    End Sub
End Class
Public Class Client
    Public Sub Listen(b As Bus)
        AddHandler b.Fired, Nothing
    End Sub
End Class
"#,
        )],
        checks: &[
            Out("Level", "App.vb:1-5 `type Level`"),
            Out("Level.High", "App.vb:4 [Level]"),
            Has("Level.High", "RaiseEvent Fired(Level.High)", "exact"),
            Def("Done", "type Done"),
            Out("Bus.Closed", "App.vb:9-17 [Bus]"),
            Def("Bus.Fired", "Fired"),
            Has("Bus.Fired", "RaiseEvent Fired(Level.High)", "exact"),
            Has("Bus.Fired", "AddHandler b.Fired, Nothing", "exact"),
        ],
    },
    Case {
        lang: "vb-property-uses",
        files: &[(
            "App.vb",
            r#"Public Class Movie
    Public Property Title As String
    Public ReadOnly Property Label As String
        Get
            Return Title & "!"
        End Get
    End Property
    Default Public Property Item(i As Integer) As String
        Get
            Return ""
        End Get
        Set(value As String)
        End Set
    End Property
End Class
Public Class Other
    Public Property Title As String
End Class
Public Class Client
    Sub Run(m As Movie, o As Other, u As Object)
        m.Title = "a"
        o.Title = "b"
        With m
            .Title = "c"
        End With
        With u.Thing(0)
            .Title = "d"
        End With
        Dim x = New Movie With {.Title = "e"}
        Dim s = $"{m.Title} f" ' m.Title in a comment
        ' Title of m
        If m.Label = "" Then m.Item(0) = "g"
        m.title = "h"
        With m
            If .Title = "i" Then Return .Title & "j"
            Dim t = o?.Title & "k"
        End With
    End Sub
    Sub Named(title As String)
        Named(title:="l")
    End Sub
End Class
"#,
        )],
        checks: &[
            Has("Movie.Title", "Return Title & \"!\"", "exact"),
            Has("Movie.Title", "m.Title = \"a\"", "exact"),
            Has("Movie.Title", ".Title = \"c\"", "exact"),
            Has("Movie.Title", "With {.Title = \"e\"}", "exact"),
            Has("Movie.Title", "{m.Title} f", "exact"),
            Not("Movie.Title", "o.Title = \"b\"", ""),
            Not("Movie.Title", ".Title = \"d\"", "exact"),
            Not("Movie.Title", "' Title of m", ""),
            Has("Movie.Title", "m.title = \"h\"", "exact"),
            Has("Movie.Title", "Return .Title & \"j\"", "exact"),
            Not("Movie.Title", "o?.Title & \"k\"", ""),
            Has("Other.Title", "o?.Title & \"k\"", "exact"),
            Not("Title", "Named(title", ""),
            Has("Movie.Label", "If m.Label = \"\"", "exact"),
            Has("Movie.Item", "m.Item(0) = \"g\"", "exact"),
        ],
    },
    Case {
        lang: "vb-call-without-parentheses",
        files: &[(
            "App.vb",
            r#"Public Class Svc
    Public Function Names() As List(Of String)
        Names = New List(Of String)
        If Names Is Nothing Then Return Nothing
    End Function
    Public Sub Tick(sender As Object, e As EventArgs)
    End Sub
End Class
Public Class SubSvc
    Inherits Svc
    Sub Again()
        Dim own = Names.Count
    End Sub
End Class
Public Class Row
    Public Names As String
    Sub Show(names As String)
        Dim a = names.Length
        Dim b = Me.Names.Length
    End Sub
End Class
Public Class Client
    Private svc As New Svc
    Sub Run(r As Row, u As Object)
        Dim n = svc.Names.Count
        If svc.Names Is Nothing Then svc.Names
        AddHandler u.Evt, AddressOf svc.Tick
        AddHandler My.App.Tick, Nothing
        Dim s = NameOf(svc.Tick)
        Dim q = r.Names
        Dim z = u.Thing.Names
    End Sub
End Class
Public Module Ext
    <Extension()>
    Public Sub Dump(l As IEnumerable(Of String))
    End Sub
End Module
Public Class Words
    Function [Next]() As Integer
    End Function
    Function Where() As Integer
    End Function
    Function Item() As String
    End Function
    Sub Run(store As List(Of String))
        For i = 0 To 3
        Next
        Dim picked = From item In store
                     Where item.Length > 1
                     Select item
        Dim act = Sub(item)
                      Trace(1, item)
                  End Sub
        Dim dump As Action = AddressOf store.Dump
    End Sub
End Class
"#,
        )],
        checks: &[
            Not("Words.Next", "in `Words.Run`", ""),
            Not("Words.Where", "Where item.Length", ""),
            Not("Words.Item", "item", "exact"),
            Has("Ext.Dump", "AddressOf store.Dump", "probable"),
            Not("Tick", "My.App.Tick", ""),
            Has("Svc.Names", "Dim n = svc.Names.Count", "exact"),
            Has(
                "Svc.Names",
                "If svc.Names Is Nothing Then svc.Names",
                "exact",
            ),
            Has("Svc.Names", "Dim own = Names.Count", "hierarchy"),
            Not("Svc.Names", "Names = New List(Of String)", ""),
            Not("Svc.Names", "If Names Is Nothing Then Return", ""),
            Not("Names", "names.Length", ""),
            Not("Names", "Me.Names.Length", ""),
            Not("Names", "Dim q = r.Names", ""),
            Has("Names", "Dim z = u.Thing.Names", "unresolved receiver"),
            Has("Svc.Tick", "AddressOf svc.Tick", "exact: method ref"),
            Has("Svc.Tick", "NameOf(svc.Tick)", "unresolved receiver"),
        ],
    },
    Case {
        lang: "vb-module-members-by-bare-name",
        files: &[(
            "App.vb",
            r#"Public Module Shortcuts
    Public Const Limit As Integer = 5
    Public Sub MsgInfo(text As String)
    End Sub
End Module
Public Class Plain
    Sub Run()
        MsgInfo("plain")
        Dim a = Limit
    End Sub
    Sub Local(counts As Integer())
        Dim msgInfo(5) As String
        Dim first = msgInfo(0)
    End Sub
End Class
Public Class MainForm
    Inherits Form
    Sub Run()
        MsgInfo("form")
    End Sub
End Class
Public Class Own
    Public Limit As Integer
    Sub MsgInfo(text As String)
    End Sub
    Sub Run()
        MsgInfo("own")
        Dim b = Limit
        Me.MsgInfo("me")
    End Sub
End Class
"#,
        )],
        checks: &[
            Has(
                "Shortcuts.MsgInfo",
                "MsgInfo(\"plain\")",
                "exact: module Shortcuts",
            ),
            Has(
                "Shortcuts.MsgInfo",
                "MsgInfo(\"form\")",
                "probable: module Shortcuts",
            ),
            Not("Shortcuts.MsgInfo", "MsgInfo(\"own\")", ""),
            Not("Shortcuts.MsgInfo", "Me.MsgInfo(\"me\")", ""),
            Not("Shortcuts.MsgInfo", "Dim first = msgInfo(0)", ""),
            Has("Shortcuts.Limit", "Dim a = Limit", "exact"),
            Not("Shortcuts.Limit", "Dim b = Limit", ""),
            Has("MsgInfo", "MsgInfo(\"plain\")", "exact: module Shortcuts"),
        ],
    },
    Case {
        lang: "vb-bare-name-is-not-the-modules-member",
        files: &[
            (
                "Util.vb",
                r#"Namespace Tools
    Public Module Util
        Public Total As Integer
        Dim Hidden As Integer
        Private Function Split(s As String, a As Integer) As String()
            Return Split(s, 1) ' own
        End Function
        Friend Function Format(s As String) As String
        End Function
    End Module
    Public Class Near
        Sub Run()
            Format("near")
            Format(1, "near")
        End Sub
    End Class
End Namespace
Public Module Exts
    <Extension()>
    Public Function Dir(instance As String) As String
    End Function
    Public Function Parent() As String
    End Function
End Module
"#,
            ),
            (
                "Page.vb",
                r#"Namespace Web
    Public Class Page
        Sub Run(s As String)
            Dim a = Split(s, ",")
            Dim b = Format("far")
            Dim c = Hidden
        End Sub
        Sub Attr(<Name("F"), Description("x, y")> dir As String)
            Use(dir)
        End Sub
        Sub Two(s As String)
            Dim d = Dir(s)
        End Sub
    End Class
End Namespace
"#,
            ),
            (
                "Imp.vb",
                "Imports Root.Tools\nPublic Class Imp\n    Sub Run()\n        Format(\"imported\")\n    End Sub\nEnd Class\n",
            ),
            (
                "Form1.vb",
                "Public Class Form1\n    Sub Go()\n        Dim p = Parent()\n    End Sub\nEnd Class\n",
            ),
            (
                "Form1.Designer.vb",
                "Partial Class Form1\n    Inherits System.Windows.Forms.Form\nEnd Class\n",
            ),
        ],
        checks: &[
            Not("Util.Split", "Dim a = Split(s, \",\")", ""),
            Has("Util.Split", "Return Split(s, 1)", "exact"),
            Not("Util.Hidden", "Dim c = Hidden", ""),
            Has("Util.Format", "Format(\"near\")", "exact: module Util"),
            Has(
                "Util.Format",
                "Format(1, \"near\")",
                "probable: module Util",
            ),
            Has("Util.Format", "Format(\"far\")", "probable: module Util"),
            Has("Util.Format", "Format(\"imported\")", "exact: module Util"),
            Not("Exts.Dir", "Use(dir)", ""),
            Has("Exts.Dir", "Dim d = Dir(s)", "exact: module Exts"),
            Has("Exts.Parent", "Dim p = Parent()", "probable: module Exts"),
        ],
    },
    Case {
        lang: "vb-property-beside-names-of-its-own",
        files: &[(
            "App.vb",
            r#"Public Class Item
    Public Property ID As Long
    Public Property Title As String
    Sub Decl(row As Object)
        Dim ID As Long = Conv(row)
        Use(ID)
    End Sub
    Sub Query()
        Dim r = From x In items Let Title = x.Name
        Dim q = From x In items Select x.Age, Title = x.Label
        Use(Title:="named")
    End Sub
    Sub Bare()
        ID = 3
        id = 4
        id += 1
        If id = 5 Then title = "k"
    End Sub
    Function Total() As Integer
        total = 7
    End Function
End Class
"#,
        )],
        checks: &[
            Not("Item.ID", "Dim ID As Long", ""),
            Not("Item.ID", "Use(ID)", ""),
            Not("Item.Title", "Let Title", ""),
            Not("Item.Title", "Title = x.Label", ""),
            Not("Item.Title", "Title:=", ""),
            Has("Item.ID", "ID = 3", "exact"),
            Has("Item.ID", "id = 4", "exact"),
            Has("Item.ID", "id += 1", "exact"),
            Has("Item.Title", "Then title = \"k\"", "exact"),
            Not("Item.Total", "total = 7", ""),
        ],
    },
    Case {
        lang: "csharp-using-static-inherited",
        files: &[(
            "App.cs",
            r#"using static Helpers.Json;
namespace Helpers { static class Json { public static string Make(int n) => ""; } }
class Other { public static string Make(int n) => ""; }
class BaseTest { protected void Arrange(int n) {} }
class Mid : BaseTest { }
class OtherBase { protected void Arrange(int n) {} }
class T1 : Mid {
    void Run() {
        Make(1);
        Arrange(2);
    }
}
"#,
        )],
        checks: &[
            Has("Json.Make", "Make(1)", "exact"),
            Not("Other.Make", "Make(1)", ""),
            Has("BaseTest.Arrange", "Arrange(2)", "exact"),
            Not("OtherBase.Arrange", "Arrange(2)", ""),
        ],
    },
    Case {
        lang: "csharp-local-shapes",
        files: &[(
            "App.cs",
            r#"using System.Collections.Generic;
using System.Linq;
class Group { public bool Has(int n) => true; }
class Other { public bool Has(int n) => true; }
class Mgr {
    private readonly Dictionary<string, Group> _groups = new();
    private Group? _g;
    async System.Collections.Generic.IAsyncEnumerable<Group> Run(IQueryable<Group> q, int size) {
        foreach (var (_, group) in _groups) group.Has(1);
        _g!.Has(2);
        var i = 0;
        await foreach (var x in q.Skip(size * i).AsAsyncEnumerable()) { x.Has(i); yield return x; }
    }
}
"#,
        )],
        checks: &[
            Has("Group.Has", "group.Has(1)", "exact"),
            Has("Group.Has", "_g!.Has(2)", "exact"),
            Has("Group.Has", "x.Has(i)", "exact"),
            Not("Other.Has", "Has(", ""),
        ],
    },
    Case {
        lang: "csharp-extension-unbounded",
        files: &[(
            "App.cs",
            r#"static class Ext {
    public static string Name(this object o) => "";
    public static void Touch<T>(this T x, int n) where T : IEntity {}
}
interface IEntity {}
class Order : IEntity {}
class Request {}
class Named { public string Name() => ""; }
class App {
    void Run(Request r, Order o, Named n) {
        r.Name();
        n.Name();
        o.Touch(1);
        r.Touch(2);
    }
}
"#,
        )],
        checks: &[
            Has("Ext.Name", "r.Name()", "exact"),
            Not("Ext.Name", "n.Name()", ""),
            Not("Named.Name", "r.Name()", ""),
            Has("Ext.Touch", "o.Touch(1)", ""),
            Not("Ext.Touch", "r.Touch(2)", ""),
        ],
    },
    Case {
        lang: "csharp-element-preserving-more",
        files: &[(
            "App.cs",
            r#"using System.Collections.Concurrent;
using System.Threading.Tasks;
class Item { public void Use(int n) {} }
class Other { public void Use(int n) {} }
class Repo { public Task<Item> GetAsync() => null; }
class App {
    ConcurrentDictionary<string, Item> _c = new();
    async Task Run(Repo r) {
        var i = await r.GetAsync().ConfigureAwait(false);
        i.Use(1);
        var j = _c.GetOrAdd("k", k => null);
        j.Use(2);
    }
}
"#,
        )],
        checks: &[
            Has("Item.Use", "i.Use(1)", "exact"),
            Has("Item.Use", "j.Use(2)", "exact"),
            Not("Other.Use", "Use(", ""),
        ],
    },
    Case {
        lang: "ts-inject-path-alias-and-barrel",
        files: &[
            (
                "tsconfig.json",
                r#"{ "compilerOptions": { "baseUrl": ".", "paths": { "@core/*": ["src/core/*"], "@core": ["src/core/index.ts"] } } }
"#,
            ),
            (
                "src/core/user.service.ts",
                r#"export class UserService { load(id: number) { return id; } }
"#,
            ),
            (
                "src/core/other.service.ts",
                r#"export class OtherService { load(id: number) { return -id; } }
"#,
            ),
            (
                "src/core/index.ts",
                r#"export * from './user.service';
export * from './other.service';
"#,
            ),
            (
                "src/feature/a.ts",
                r#"import { inject } from '@angular/core';
import { UserService } from '@core/user.service';
export function a() {
  const u = inject(UserService);
  u.load(21);
}
"#,
            ),
            (
                "src/feature/b.ts",
                r#"import { inject } from '@angular/core';
import { UserService, OtherService } from '@core';
export function b() {
  const u = inject(UserService);
  u.load(22);
  const o = inject(OtherService);
  o.load(23);
}
"#,
            ),
            // tsconfig `paths` maps `@app/*` onto `apps/web/src/app/*`: deeper than the import.
            (
                "apps/web/src/app/services/token.service.ts",
                r#"export class TokenService { drop() { return 1; } }
"#,
            ),
            (
                "apps/web/src/app/header.ts",
                r#"import { inject } from '@angular/core';
import { TokenService } from '@app/web/services/token.service';
export class Header {
  private readonly tokens = inject(
    TokenService
  );
  logout() { this.tokens.drop(); }
}
"#,
            ),
        ],
        checks: &[
            Has("UserService.load", "u.load(21)", "exact"),
            Has("UserService.load", "u.load(22)", "exact"),
            Not("UserService.load", "o.load(23)", ""),
            Has("TokenService.drop", "this.tokens.drop()", "exact"),
        ],
    },
    Case {
        lang: "ts-bare-name-is-no-field",
        files: &[
            (
                "a.ts",
                r#"export class Repo { save(x: number) { return x; } }
export class Other { save(x: number) { return -x; } }
export const repo = new Other();
"#,
            ),
            (
                "b.ts",
                r#"import { repo, Repo } from './a';
import { inject } from '@angular/core';
export class Svc {
  private repo = inject(Repo);
  run() {
    repo.save(1);
    this.repo.save(3);
  }
}
"#,
            ),
        ],
        checks: &[
            Has("Other.save", "repo.save(1)", "exact"),
            Not("Repo.save", "repo.save(1)", ""),
            Has("Repo.save", "this.repo.save(3)", "exact"),
        ],
    },
    Case {
        lang: "java-lombok-callees-by-name",
        files: &[
            (
                "Post.java",
                r#"import lombok.Data;
@Data
public class Post {
    private String title;
    private String body;
}
"#,
            ),
            (
                "Use.java",
                r#"public class Use {
    void fill(Post p) {
        p.setTitle("t");
        p.setBody("b");
    }
}
"#,
            ),
        ],
        checks: &[
            Out("Use.fill", "setBody():"),
            Out("Use.fill", "setTitle():"),
        ],
    },
    Case {
        lang: "csharp-generic-type-is-no-member",
        files: &[(
            "A.cs",
            r#"using System.Collections.Generic;
namespace App {
public class Result<T> { public T Value; }
public class Job {
  public int Result { get; set; }
  void M() {
    var x = Result + 1;
    Result<int> y = null;
    var z = new Result<string>();
  }
}
}
"#,
        )],
        checks: &[
            Has("Job.Result", "var x = Result + 1;", ""),
            Not("Job.Result", "Result<int> y", ""),
            Not("Job.Result", "new Result<string>()", ""),
        ],
    },
    Case {
        lang: "java-same-name-in-two-packages",
        files: &[
            (
                "src/com/acme/svc/UserService.java",
                r#"package com.acme.svc;
public class UserService { public Object find(Long id) { return null; } }
"#,
            ),
            (
                "src/com/acme/other/UserService.java",
                r#"package com.acme.other;
public class UserService {
  public Object find(Long id) { return null; }
  public void use() { find(1L); }
}
"#,
            ),
            (
                "src/com/acme/other/Client.java",
                r#"package com.acme.other;
public class Client {
  private final UserService userService = new UserService();
  void go() {
    userService.find(2L);
    com.acme.svc.UserService s = null;
    s.find(3L);
  }
}
"#,
            ),
            (
                "src/com/acme/web/UserController.java",
                r#"package com.acme.web;
import com.acme.svc.UserService;
public class UserController {
  private UserService userService;
  Object get(Long id) { return userService.find(id); }
}
"#,
            ),
        ],
        checks: &[
            Has("com.acme.svc.UserService.find", "s.find(3L)", "exact"),
            Has(
                "com.acme.svc.UserService.find",
                "return userService.find(id)",
                "exact",
            ),
            Not("com.acme.svc.UserService.find", "userService.find(2L)", ""),
            Not("com.acme.svc.UserService.find", "find(1L)", ""),
            Has(
                "com.acme.other.UserService.find",
                "userService.find(2L)",
                "exact",
            ),
            Not(
                "com.acme.other.UserService.find",
                "return userService.find(id)",
                "",
            ),
            NoOut("com.acme.svc.UserService.find", "other/UserService.java:2"),
        ],
    },
    Case {
        lang: "csharp-same-name-undecided-is-probable",
        files: &[
            (
                "A/Repo.cs",
                r#"namespace App.A;
public class Repo { public void Save(int x) {} }
"#,
            ),
            (
                "B/Repo.cs",
                r#"namespace App.B;
public class Repo { public void Save(int x) {} }
"#,
            ),
            (
                "C/UseA.cs",
                r#"using App.A;
namespace App.C;
public class UseA { private Repo r; void Go() { r.Save(1); } }
"#,
            ),
            (
                "C/UseB.cs",
                r#"namespace App.B;
public class UseB { private Repo r; void Go() { r.Save(2); } }
"#,
            ),
            (
                "C/Both.cs",
                r#"using App.A;
using App.B;
namespace App.C;
public class Both { private Repo r; void Go() { r.Save(3); } }
"#,
            ),
        ],
        checks: &[
            Has("App.A.Repo.Save", "r.Save(1)", "exact"),
            Not("App.A.Repo.Save", "r.Save(2)", ""),
            Has("App.A.Repo.Save", "r.Save(3)", "probable"),
            Not("App.A.Repo.Save", "r.Save(3)", "exact"),
        ],
    },
    Case {
        lang: "java-switch-pattern-and-optional-lambda",
        files: &[
            (
                "Shape.java",
                r#"sealed interface Shape permits Circle, Square { double area(); }
record Circle(double r) implements Shape { public double area() { return r; } }
record Square(double s) implements Shape { public double area() { return s; } public Square grow() { return this; } }
class Address { String format() { return ""; } }
class User { Address getAddress() { return null; } }
interface Users { java.util.Optional<User> findById(long id); }
"#,
            ),
            (
                "A.java",
                r#"class A {
  Users users;
  double t(Shape s) {
    return switch (s) {
      case Circle c -> c.area();
      case Square sq -> sq.grow().area();
    };
  }
  String city(long id) {
    return users.findById(id).map(u -> u.getAddress()).map(a -> a.format()).orElse("");
  }
}
"#,
            ),
        ],
        checks: &[
            Has("Circle.area", "c.area()", "exact"),
            Not("Circle.area", "sq.grow().area()", ""),
            Has("Address.format", "a.format()", "exact"),
        ],
    },
    // JLS 8.4.8: a class declaring no `meta` means the inherited one, which a call on any type
    // above it may run; a sibling's own calls never reach the class.
    Case {
        lang: "java-inherited-member-of-the-owner",
        files: &[(
            "A.java",
            r#"interface Op { String meta(); }
interface Ext extends Op { }
abstract class AbsExt implements Ext {
  public String meta() { return ""; }
  static int mk() { return 1; }
}
class Cat extends AbsExt {
  String own() { return meta() + "own"; }
  String up() { return super.meta() + "up"; }
}
class Post extends AbsExt {
  String own() { return this.meta() + "sibling"; }
  String up() { return super.meta() + "sibling up"; }
}
class Use {
  void a(Op op) { op.meta(); }
  void b(Ext ext) { ext.meta(); }
  void c(AbsExt abs) { abs.meta(); }
  void d(Cat cat) { cat.meta(); }
  void e(Post post) { post.meta(); }
  void f() { AbsExt.mk(); }
  void g(Lynx lynx, Own own) { lynx.meta(); own.meta(); }
}
class Lynx extends Cat { }
class Own extends Cat { public String meta() { return "o"; } }
"#,
        )],
        checks: &[
            Has("Cat.meta", "lynx.meta()", "hierarchy"),
            Has("Cat.meta", "own.meta()", "hierarchy"),
            Has("Cat.meta", "meta() + \"own\"", "exact"),
            Has("Cat.meta", "super.meta() + \"up\"", "hierarchy"),
            Has("Cat.meta", "op.meta()", "hierarchy"),
            Has("Cat.meta", "ext.meta()", "hierarchy"),
            Has("Cat.meta", "abs.meta()", "hierarchy"),
            Has("Cat.meta", "cat.meta()", "exact"),
            Not("Cat.meta", "this.meta()", ""),
            Not("Cat.meta", "sibling up", ""),
            Not("Cat.meta", "post.meta()", ""),
            Has("Cat.mk", "AbsExt.mk()", "hierarchy"),
        ],
    },
    // The superclass is the declared class, whatever outside interface (`Closeable`) an earlier
    // file named first.
    Case {
        lang: "java-superclass-beside-an-outside-interface",
        files: &[
            (
                "A1.java",
                "import java.io.Closeable;\nclass First1 implements Closeable { void z(Closeable c, Base b) { b.go(); } }\n",
            ),
            (
                "C1.java",
                r#"import java.io.Closeable;
class Foo1 extends Base implements Closeable { }
class Fox1 extends Mid implements Closeable { }
class Use { void u(Foo1 foo, Fox1 fox) { foo.go(); fox.go(); } }
"#,
            ),
            (
                "Z.java",
                r#"interface Iface { void go(); }
class Base implements Iface { public void go() { } }
class Mid extends Base { public void go() { } }
"#,
            ),
        ],
        checks: &[
            Has("Base.go", "foo.go()", "exact"),
            Has("Base.go", "fox.go()", "hierarchy"),
            Has("Iface.go", "foo.go()", "hierarchy"),
            Has("Iface.go", "fox.go()", "hierarchy"),
        ],
    },
    Case {
        lang: "java-inherited-member-below-the-owner",
        files: &[(
            "A.java",
            r#"class BaseE { Integer id; public Integer getId() { return id; } }
class Named extends BaseE { }
class Pet extends Named { }
class Vet extends BaseE { }
class Use { void a(Pet pet) { pet.getId(); } }
class Use2 { void b(Vet vet) { vet.getId(); } }
"#,
        )],
        checks: &[
            Has("Named.getId", "pet.getId()", "hierarchy"),
            Not("Named.getId", "b(Vet vet) { vet.getId(); }", ""),
            Has("BaseE.getId", "pet.getId()", "exact"),
        ],
    },
    // `Mono<Page<Item>>` holds a page, `Optional<List<Item>>` a list; a loop reads its items.
    Case {
        lang: "java-lambda-on-a-wrapped-generic",
        files: &[(
            "A.java",
            r#"import java.util.List;
import java.util.Optional;
import reactor.core.publisher.Mono;
class Page<T> { boolean hasNext() { return false; } }
class Item { void hit() { } }
class Use {
  Mono<Page<Item>> list(int i) { return null; }
  Optional<List<Item>> items() { return null; }
  Mono<Void> a() { return list(1).flatMap(page -> Mono.empty().then(page.hasNext() ? a() : null)); }
  void b(Optional<Page<Item>> o) { o.map(p -> p.hasNext()); }
  void c() { for (Item it : items().get()) { it.hit(); } }
  void d() { for (Item x : items().get()) { x.hit(); } items().get().forEach(y -> y.hit()); }
  void e() { items().map(l -> l.get(0)).ifPresent(z -> z.hit()); }
}
"#,
        )],
        checks: &[
            Has("Page.hasNext", "page.hasNext()", "exact"),
            Has("Page.hasNext", "p.hasNext()", "exact"),
            Has("Item.hit", "it.hit()", "exact"),
            Has("Item.hit", "y.hit()", "exact"),
            Has("Item.hit", "z.hit()", "exact"),
        ],
    },
    // A fluent method returning `T extends Base<T>` returns the subclass.
    Case {
        lang: "java-self-type-parameter",
        files: &[(
            "A.java",
            r#"class Base<T extends Base<T>> { public T no(String k) { return null; } }
class Kid extends Base<Kid> {
  public Done end() { return null; }
  public Kid only(String k) { return this; }
}
class Own extends Base<Own> { public Own no(String k) { return this; } }
class Done { void ok() { } }
class Use {
  void u(Kid k) { k.no("x").no("y").only("z").end().ok(); }
  void v(Own o) { o.no("own").no("own2"); }
}
"#,
        )],
        checks: &[
            Has("Done.ok", "end().ok()", "exact"),
            Has("Kid.only", "only(\"z\")", "exact"),
            Has("Base.no", "no(\"y\")", "exact"),
            Has("Own.no", "no(\"own2\")", "exact"),
        ],
    },
    // The supertype's qualifier tells `LabelSelector.Builder` from the class extending it.
    Case {
        lang: "java-extends-a-type-of-its-own-name",
        files: &[
            (
                "a/LabelSelector.java",
                r#"package a;
public class LabelSelector {
  public static class Builder<T extends Builder<T>> { public T notExists(String k) { return null; } }
}
"#,
            ),
            (
                "b/ListOptions.java",
                r#"package b;
import a.LabelSelector;
public class ListOptions {
  public static OptBuilder make() { return null; }
  public static class OptBuilder {
    public Builder labelSelector() { return null; }
    public ListOptions build() { return null; }
  }
  @Deprecated(since = "{1}")
  public static class Builder extends LabelSelector.Builder<Builder> { public OptBuilder end() { return null; } }
}
class Use {
  void u() { ListOptions.make().labelSelector().notExists("x").end().build(); }
  void v(ListOptions.Builder p) { p.notExists("y"); }
}
"#,
            ),
        ],
        checks: &[
            Has("Builder.notExists", "notExists(\"x\")", "exact"),
            Has("Builder.notExists", "notExists(\"y\")", "exact"),
            Has("a.Builder.notExists", "notExists(\"y\")", "exact"),
            Has("OptBuilder.build", "end().build()", "exact"),
        ],
    },
    Case {
        lang: "java-inherited-member-of-a-twin",
        files: &[
            (
                "p/A.java",
                r#"package p;
class AbsExt { public String meta() { return ""; } }
class Cat extends AbsExt { String own() { return meta() + "own"; } }
class Use { void d(Cat cat) { cat.meta(); } }
"#,
            ),
            ("q/Cat.java", "package q;\nclass Cat { void other() { } }\n"),
            (
                "q/Dog.java",
                "package q;\nclass Dog { String meta() { return other(); } String other() { return \"\"; } }\n",
            ),
            (
                "p/Dog.java",
                "package p;\nclass Dog extends AbsExt { String own() { return meta() + \"dog\"; } }\n",
            ),
        ],
        checks: &[
            // One twin declares the member, the other inherits it.
            Has("Dog.meta", "meta() + \"dog\"", "exact"),
            Has("Cat.meta", "cat.meta()", "exact"),
            Has("Cat.meta", "meta() + \"own\"", "exact"),
            Has("p.Cat.meta", "cat.meta()", "exact"),
        ],
    },
    // `this.MAPPER.map()`: a constant is a field, not a type of a package `this` (or `holder`).
    Case {
        lang: "java-constant-field-chain",
        files: &[(
            "A.java",
            r#"class Mapper { int map(int i) { return i; } }
class Holder { final Mapper MAPPER = new Mapper(); }
class Base { Holder held; }
class U extends Base {
  private final Mapper MAPPER = new Mapper();
  void a() { this.MAPPER.map(1); }
  void b() { MAPPER.map(2); }
  void c() { held.MAPPER.map(3); }
  class In { void d() { U.this.MAPPER.map(4); } }
}
"#,
        )],
        checks: &[
            Has("Mapper.map", "this.MAPPER.map(1)", "exact"),
            Has("Mapper.map", "MAPPER.map(2)", "exact"),
            Has("Mapper.map", "held.MAPPER.map(3)", "exact"),
            Has("Mapper.map", "U.this.MAPPER.map(4)", "exact"),
        ],
    },
    Case {
        lang: "java-calls-through-kotlin-declarations",
        files: &[
            (
                "Svc.kt",
                r#"package p
class Svc { fun findOrder(): Order = Order() }
interface Port { fun run() }
"#,
            ),
            (
                "A.java",
                r#"package p;
class Order { void cancel() { } }
class Impl implements Port { public void run() { } }
class Use {
  void a(Svc svc) { svc.findOrder().cancel(); }
  void b(Port port) { port.run(); }
}
"#,
            ),
        ],
        checks: &[
            Has("Order.cancel", "svc.findOrder().cancel()", "exact"),
            Has("Impl.run", "port.run()", "hierarchy"),
        ],
    },
    // JLS 8.4.8: a private method is not inherited.
    Case {
        lang: "java-private-is-not-inherited",
        files: &[(
            "A.java",
            r#"interface I { default void ping() { } }
class P { private void ping() { } private void log() { } }
class S extends P implements I { }
class Outer {
  void log() { }
  class Inner extends P { void f() { log(); } }
}
class Use { void u(S s) { s.ping(); } }
"#,
        )],
        checks: &[
            Has("I.ping", "s.ping()", "exact"),
            Not("P.ping", "s.ping()", ""),
            Has("Outer.log", "log();", "exact"),
            Not("P.log", "f() { log(); }", ""),
        ],
    },
    // JLS 15.11.2: plain `super` is the superclass, never a superinterface.
    Case {
        lang: "java-super-is-the-superclass",
        files: &[(
            "A.java",
            r#"interface Speaker { default void speak() { } }
class Animal { public void speak() { } }
class Dog extends Animal implements Speaker { public void speak() { super.speak(); } }
"#,
        )],
        checks: &[
            Has("Animal.speak", "super.speak()", "exact"),
            Not("Speaker.speak", "super.speak()", ""),
        ],
    },
    // `load()` of a supertype stays beside the type's own `load(String)`; a call of the supertype
    // whose argument the queried method cannot take never runs it.
    Case {
        lang: "java-inherited-overloads-beside-own",
        files: &[(
            "A.java",
            "class Item { void go() { } }\nclass Base {\n    Item load() { return null; }\n    void save(Base b) { }\n}\nclass Mid extends Base {\n    String load(String a) { return null; }\n}\nclass Leaf extends Mid {\n    void save(String s) { }\n}\nclass Use {\n    void u(Mid m, Base b) {\n        m.load().go(); // inherited-overload\n        b.save(new Base()); // base-only\n        b.save(null); // open\n    }\n}\n",
        )],
        checks: &[
            Has("Item.go", "// inherited-overload", "exact"),
            Not("Leaf.save", "// base-only", ""),
            Has("Base.save", "// base-only", "exact"),
            Has("Leaf.save", "// open", "hierarchy"),
        ],
    },
    // An overload of another type of the hierarchy: the one that takes the arguments' number,
    // and `probable` where only their types tell the two apart.
    Case {
        lang: "java-overloads-across-the-hierarchy",
        files: &[(
            "A.java",
            r#"class Base {
  void run(int a, int b) { }
  void log(Object o) { }
  static Base of(int i) { return null; }
}
class Sub extends Base {
  void run(String s) { }
  private void log(String s) { }
  static Base of(String s) { return null; }
  void f() { log(42); }
  void g() { log(Ext.any()); }
}
class Use { void u(Sub sub) { sub.run(1, 2); Sub.of(5); } }
"#,
        )],
        checks: &[
            Not("Sub.run", "sub.run(1, 2)", ""),
            Has("Base.run", "sub.run(1, 2)", "exact"),
            Has("Base.log", "log(42)", "exact"),
            Not("Sub.log", "log(42)", ""),
            Has("Base.log", "log(Ext.any())", "probable"),
            Has("Base.of", "Sub.of(5)", "exact"),
            Not("Sub.of", "Sub.of(5)", ""),
        ],
    },
    Case {
        lang: "java-nearest-outer-field",
        files: &[(
            "A.java",
            r#"class X { void hit() { } }
class Y { void hit() { } }
class A { X f; class B { Y f; class C { void g() { f.hit(); } } } }
"#,
        )],
        checks: &[
            Has("Y.hit", "f.hit()", "exact"),
            Not("X.hit", "f.hit()", ""),
        ],
    },
    // `new Pet(1)` in `Ctl` is no call of a member `Ctl.Pet`; `Dto.Dto` of a record with no
    // written constructor is answered as the type, with every use of it.
    Case {
        lang: "java-new-is-no-member-call",
        files: &[(
            "A.java",
            r#"record Dto(int a) { }
class Pet { Pet(int a) { } }
class Ctl {
  Pet make() { return new Pet(1); }
  Dto dto() { return new Dto(2); }
  boolean is(Object o) { return o instanceof Dto; }
}
"#,
        )],
        checks: &[
            Has("Pet.Pet", "new Pet(1)", "exact"),
            Not("Ctl.Pet", "new Pet(1)", ""),
            Has("Dto.Dto", "new Dto(2)", "exact"),
            Has("Dto.Dto", "o instanceof Dto", "exact"),
        ],
    },
    // The JDK's maps, for callers and for callees (whose receivers the rules type too). A type
    // parameter nothing binds is no type: the call is listed as a guess, not left out.
    Case {
        lang: "java-map-views-and-callee-receivers",
        files: &[(
            "A.java",
            r#"import java.util.*;
class Node { void hit() { } }
class Other { }
class Uses {
  void views(Map<String, Node> m) { m.values().stream().forEach(v -> v.hit()); }
  void entries(Map<String, Node> m) { for (var e : m.entrySet()) e.getValue().hit(); }
  void keys(TreeMap<Node, Other> k) { k.keySet().iterator().next().hit(); }
  void raw(Map r) { r.values().forEach(x -> x.hit()); }
}
class Box<V extends Node> { List<V> all; void each() { all.forEach(b -> b.hit()); } }
"#,
        )],
        checks: &[
            Has("Node.hit", "v -> v.hit()", "exact"),
            Has("Node.hit", "e.getValue().hit()", "exact"),
            Has("Node.hit", "k.keySet()", "exact"),
            Has(
                "Node.hit",
                "x -> x.hit()",
                "probable: receiver of unknown type",
            ),
            Has(
                "Node.hit",
                "b -> b.hit()",
                "probable: receiver of unknown type",
            ),
            Out("Uses.views", "Node.hit():2"),
            Out("Uses.entries", "Node.hit():2"),
            Out("Uses.keys", "Node.hit():2"),
        ],
    },
    Case {
        lang: "java-callees-through-static-imports",
        files: &[
            (
                "q/Queries.java",
                "package q;\npublic class Queries {\n  public static Cond isNull(String f) { return null; }\n  public static Cond only(String f) { return null; }\n}\n",
            ),
            (
                "q/Cond.java",
                "package q;\npublic class Cond { public void run() { } }\n",
            ),
            (
                "b/Base.java",
                "package b;\npublic class Base { protected q.Cond isNull(String f) { return null; } }\n",
            ),
            (
                "a/Uses.java",
                r#"package a;
import static q.Queries.*;
class Uses { void all() { isNull("x"); } void chain() { isNull("y").run(); } }
"#,
            ),
            (
                "a/One.java",
                r#"package a;
import static q.Queries.only;
class One { void one() { only("x"); } }
"#,
            ),
            (
                "a/Sub.java",
                r#"package a;
import b.Base;
import static q.Queries.*;
class Sub extends Base { void own() { isNull("z"); } }
"#,
            ),
        ],
        checks: &[
            Out("Uses.all", "isNull():3"),
            Out("Uses.all", "Queries.java"),
            Out("Uses.chain", "run():2"),
            Out("One.one", "only():4"),
            Out("Sub.own", "Base.java"),
            NoOut("Sub.own", "Queries.java"),
        ],
    },
    Case {
        lang: "java-types-through-generic-bases-and-own-names",
        files: &[
            (
                "g/G.java",
                r#"package g;
import java.util.List;
class Item { void go() { } int w; }
class Base<T> { T one() { return null; } T get(int i) { return null; } T fld; List<T> all; }
class Mid<S> extends Base<S> { }
class Sub extends Base<Item> {
  P p;
  void a1() { one().go(); }
  void a2() { fld.go(); }
  int a3() { return one().w; }
  void a4() { all.get(0).go(); }
  void a5() { p.f(one()); }
  void a6() { p.f(fld); }
}
class Far extends Mid<Item> { void b1() { one().go(); } void b2() { fld.go(); } }
class P { void f(Item i) { } void f(String s) { } }
class Out { void c1(Sub s) { s.fld.go(); } void c2(Base<Item> b) { b.all.get(0).go(); } }
"#,
            ),
            (
                "r/R.java",
                r#"package r;
class Node { void hit() { } }
class Result<V> { Node one() { return null; } void m2() { one().hit(); } }
class Holder { void h(Result<Node> b) { b.one().hit(); } }
"#,
            ),
            (
                "e/E.java",
                r#"package e;
import java.util.*;
class Node { void sit() { } }
class Entry { Node getValue() { return null; } }
class Other { void sit() { } }
class Uses {
  void vals(Map<String, Other> m) { for (var e : m.entrySet()) e.getValue().sit(); }
  void typed(Map<String, Other> m) { for (Map.Entry<String, Other> x : m.entrySet()) x.getValue().sit(); }
  void own(Entry o) { o.getValue().sit(); }
}
"#,
            ),
            (
                "s/S.java",
                r#"package s;
class Strm { Strm stream() { return this; } }
class Sink { void only(Strm s) { } void only(String s) { } void u(Strm s) { only(s.stream()); } }
"#,
            ),
        ],
        checks: &[
            Out("Sub.a1", "go():3"),
            Out("Sub.a2", "go():3"),
            Out("Sub.a4", "go():3"),
            Out("Far.b1", "go():3"),
            Out("Far.b2", "go():3"),
            Out("Out.c1", "go():3"),
            Out("Out.c2", "go():3"),
            Has("Item.go", "one().go()", "exact"),
            Has("Item.w", "one().w", "exact"),
            Has("P.f(Item)", "p.f(one())", "exact"),
            Has("P.f(Item)", "p.f(fld)", "exact"),
            Out("Holder.h", "one():3"),
            NoOut("Result.m2", "r.Result"),
            Has("Other.sit", "e.getValue().sit()", "exact"),
            Has("Other.sit", "x.getValue().sit()", "exact"),
            NoOut("e.Node.sit", "e.getValue().sit()"),
            NoOut("e.Node.sit", "x.getValue().sit()"),
            NoOut("Entry.getValue", "e.getValue()"),
            Has("Entry.getValue", "o.getValue()", "exact"),
            Has("Sink.only(Strm)", "only(s.stream())", "exact"),
        ],
    },
    // `ADao extends BaseDao implements IADao`: a call on the sub-interface runs the base method.
    Case {
        lang: "java-base-method-through-sub-interface",
        files: &[(
            "A.java",
            r#"interface IDao { int byId(int id); }
interface ADao extends IDao { }
interface BDao extends IDao { }
abstract class BaseDao implements IDao { public int byId(int id) { return id; } }
class ADaoImpl extends BaseDao implements ADao { }
class BDaoImpl extends BaseDao implements BDao { public int byId(int id) { return 0; } }
class Uses {
  int a(ADao a) { return a.byId(1); }
  int b(BDao b) { return b.byId(2); }
}
"#,
        )],
        checks: &[
            Has("BaseDao.byId", "a.byId(1)", "hierarchy"),
            Not("BaseDao.byId", "b.byId(2)", ""),
            Has("BDaoImpl.byId", "b.byId(2)", "hierarchy"),
            Not("BDaoImpl.byId", "a.byId(1)", ""),
        ],
    },
    // JLS 8.4.8: the inherited method implements only one of the same erased parameter types.
    Case {
        lang: "java-base-method-of-other-parameters",
        files: &[(
            "A.java",
            r#"class BaseDao {
  public void one(String s) {}
  public void put(java.util.List<String> l) {}
}
abstract class GenBase<T> { public void add(T t) {} }
interface IAbs { void one(int a); void put(List<String> l); void add(User u); }
abstract class AbsDao extends BaseDao implements IAbs { }
abstract class AbsGen extends GenBase<User> implements IAbs { }
class User { }
class Uses {
  void a(IAbs o, User u) { o.one(1); }
  void b(IAbs o, User u) { o.put(null); }
  void c(IAbs o, User u) { o.add(u); }
}
"#,
        )],
        checks: &[
            Not("BaseDao.one", "o.one(1)", ""),
            Has("BaseDao.put", "o.put(null)", "hierarchy"),
            Has("GenBase.add", "o.add(u)", "hierarchy"),
        ],
    },
    // Seven owners of an injected field; `order` is a variable and no type.
    Case {
        lang: "java-bare-field-of-many-owners",
        files: &[(
            "A.java",
            r#"class Conf { int port() { return 1; } }
class S1 { Conf shopConf; int go() { return shopConf.port(); } }
class S2 { Conf shopConf; int go() { return shopConf.port(); } }
class S3 { Conf shopConf; int go() { return shopConf.port(); } }
class S4 { Conf shopConf; int go() { return shopConf.port(); } }
class S5 { Conf shopConf; int go() { return shopConf.port(); } }
class S6 { Conf shopConf; int go() { return shopConf.port(); } }
class S7 { Conf shopConf; Object give() { return java.util.List.of(shopConf); } }
class S8 { Conf shopConf; int go() { return shopConf
    .port(); } }
class P { int read(Conf order) { return order.port(); } }
"#,
        )],
        checks: &[
            Def("shopConf", "class S7"),
            Has("shopConf", "List.of(shopConf)", "exact"),
            NoOut("shopConf", "static"),
            NoOut("shopConf", "variable"),
            Has("order", "order.port()", "probable"),
            NoOut("order", "static"),
        ],
    },
    Case {
        lang: "java-type-uses-in-expressions-and-headers",
        files: &[
            (
                "p/Order.java",
                "package p;\npublic class Order {\n  public static int MAX = 3;\n  public int code() { return 1; }\n  public interface Visitor { }\n  public static class Line { }\n  public enum State { OPEN }\n}\n",
            ),
            (
                "p/Uses.java",
                r#"package p;
import java.util.*;
class Uses {
  int max = Order.MAX;
  Object line = new Order.Line();
  Object state = Order.State.OPEN;
  Object ref(List<Order> l) {
    return l.stream().map(Order::code); }
  Object cast(Object o) { return (Order) o; }
  Object array() { return new Order[3]; }
  Object arg() { return new ArrayList<Order>(); }
  Object witness() { return Uses.<Order>id(null); }
  static <T> T id(T t) { return t; }
  <T extends Order> void bound() { }
}
class Impl implements Order.Visitor { }
abstract class Box implements Comparable<Order> { }
"#,
            ),
        ],
        checks: &[
            Has("Order", "Order.MAX", "exact"),
            Has("Order", "new Order.Line()", "exact"),
            Has("Order", "Order.State.OPEN", "exact"),
            Has("State", "Order.State.OPEN", "exact"),
            Has("Order", "Order::code", "exact"),
            Has("Order", "(Order) o", "exact"),
            Has("Order", "new Order[3]", "exact"),
            Has("Order", "new ArrayList<Order>()", "exact"),
            Has("Order", "Uses.<Order>id", "exact"),
            Has("Order", "<T extends Order>", "exact"),
            Has("Order", "implements Order.Visitor", "exact"),
            Has("Order", "Comparable<Order>", "exact"),
        ],
    },
    // MyBatis: the SQL of a statement names tables, its markup classes and properties.
    Case {
        lang: "java-mybatis-mapper-xml",
        files: &[
            (
                "schema.sql",
                "CREATE TABLE t_tenant (\n  id int,\n  tenant_code varchar(64)\n);\nCREATE TABLE t_user (id int);\n",
            ),
            (
                "shop/Tenant.java",
                "package shop;\n@TableName(\"t_tenant\")\npublic class Tenant { private String tenantCode; }\n",
            ),
            (
                "shop/User.java",
                "package shop;\npublic class User { private String tenantCode; }\n",
            ),
            (
                "mapper/TenantMapper.xml",
                r##"<?xml version="1.0" encoding="UTF-8"?>
<mapper namespace="shop.TenantMapper">
  <resultMap id="base" type="shop.Tenant">
    <result column="tenant_code" property="tenantCode"/>
    <collection property="users" ofType="shop.User">
      <result column="user_code" property="tenantCode"/>
    </collection>
  </resultMap>
  <sql id="visible">
    from t_tenant v where v.id &lt; 3
  </sql>
  <select id="list" resultMap="base">
    select <include refid="columns"/>, <![CDATA[ a < 3 as low, (select max(id) from t_user) ]]>
    from t_tenant t
    <where><if test="code > 1 and tenantCode != null">tenant_code = #{row.tenantCode}</if></where>
  </select>
  <!-- select * from t_tenant gone -->
  <update id="rename" parameterType="shop.Tenant">
    update t_tenant
    <set>tenant_code = #{tenantCode,jdbcType=VARCHAR}</set>
  </update>
  <insert id="put" parameterType="shop.User">
    REPLACE INTO t_user (tenant_code) values (#{tenantCode, jdbcType=CHAR})
  </insert>
</mapper>
"##,
            ),
            (
                "pom.xml",
                "<project><name>t_tenant</name><type>Tenant</type></project>\n",
            ),
        ],
        checks: &[
            Has("t_tenant", "from t_tenant v", "exact"),
            Has("t_tenant", "from t_tenant t", "exact"),
            Has("t_tenant", "update t_tenant", "exact"),
            Has("t_tenant", "@TableName", "probable"),
            Not("t_tenant", "gone", ""),
            Has("t_user", "REPLACE INTO t_user", "exact"),
            Has("t_user", "CDATA", "exact"),
            Has("tenant_code", "column=\"tenant_code\"", "unresolved"),
            Has("Tenant", "type=\"shop.Tenant\"", "probable"),
            Has("Tenant", "parameterType=\"shop.Tenant\"", "probable"),
            Not("Tenant", "shop.User", ""),
            Has("Tenant.tenantCode", "column=\"tenant_code\"", "probable"),
            Has("Tenant.tenantCode", "jdbcType=VARCHAR", "probable"),
            Out("Tenant.tenantCode", "TenantMapper.xml:15"),
            Not("Tenant.tenantCode", "user_code", ""),
            Not("Tenant.tenantCode", "jdbcType=CHAR", ""),
            Has("User.tenantCode", "user_code", "probable"),
        ],
    },
    // A UI component named like the class does not hide the uses of the class.
    Case {
        lang: "java-type-uses-beside-a-ui-component",
        files: &[
            (
                "A.java",
                r#"class Order { }
class Service {
  java.util.List<Order> cache;
  void save(Order order) { }
  Order make() {
    return new Order(); }
}
"#,
            ),
            (
                "ui/index.tsx",
                "const Order = defineComponent({ name: 'order' })\nexport default Order\n",
            ),
        ],
        checks: &[
            Has("Order", "cache", "exact"),
            Has("Order", "void save(Order order)", "exact"),
            Has("Order", "Order make()", "exact"),
            Has("Order", "new Order()", "exact"),
            Has("Order", "export default Order", "exact"),
        ],
    },
    Case {
        lang: "csharp-query-syntax-select-first-and-moq",
        files: &[(
            "R.cs",
            r#"using System.Linq;
using System.Collections.Generic;
public class Child { public void Ping() {} }
public class Order { public Child Child; public Order WithTotal(int n) => this; }
public class Other { public Order WithTotal(int n) => null; public void Ping() {} }
public interface IRepository<T> { T Get(int id); IQueryable<T> Query(); }
public class Svc {
  IRepository<Order> repo;
  void M() {
    var q = from x in repo.Query() where x != null select x.WithTotal(1);
    repo.Query().Select(o => o.Child).First().Ping();
  }
}
public class T1 {
  private readonly Mock<IRepository<Order>> _repo = new();
  void F() {
    _repo.Setup(r => r.Get(1));
  }
}
"#,
        )],
        checks: &[
            Has("Order.WithTotal", "select x.WithTotal(1)", "exact"),
            Has("Child.Ping", "First().Ping()", "exact"),
            Not("Other.Ping", "First().Ping()", ""),
            Has("IRepository.Get", "r.Get(1)", "exact"),
        ],
    },
    Case {
        lang: "ts-getter-generic-field-hooks-and-arrows",
        files: &[
            (
                "g.ts",
                r#"export class Logger { warn(m: string) {} }
export class Other { warn(m: string) {} }
export class Svc<T> { constructor(public dep: T) {} get(): T { return this.dep; } }
export class Holder {
  private s = new Svc<Logger>(new Logger());
  private get log() { return this.s.get(); }
  run() {
    this.log.warn('a');
    this.s.dep.warn('b');
  }
}
"#,
            ),
            (
                "ctx.tsx",
                r#"import { createContext, useContext } from 'react';
export class CartStore { add(id: string) {} }
export const CartContext = createContext<CartStore>(new CartStore());
export function useCart() { return useContext(CartContext); }
export function Button() {
  const cart = useCart();
  cart.add('x');
}
"#,
            ),
            (
                "arrows.ts",
                r#"export class Ctx { json(x: number) { return x; } }
export class Repo { save(x: number) { return x; } }
export type Handler = (c: Ctx) => number;
export function outer() {
  const h: Handler = (c) => c.json(1);
  const make = () => new Repo();
  make().save(2);
}
"#,
            ),
        ],
        checks: &[
            Has("Logger.warn", "this.log.warn('a')", "exact"),
            Has("Logger.warn", "this.s.dep.warn('b')", "exact"),
            Not("Other.warn", "warn(", ""),
            Has("CartStore.add", "cart.add('x')", "exact"),
            Has("Ctx.json", "c.json(1)", "exact"),
            Has("Repo.save", "make().save(2)", "exact"),
        ],
    },
    Case {
        lang: "vue-ts-subscript-receivers",
        files: &[
            (
                "Comp.vue",
                r#"<template><div></div></template>
<script lang="ts">
import { Store } from "./store";
export function run(xs: Store[], pair: [Store, number], o: { k: Store }) {
  xs[0].save(); // v-digit
  pair[0].save(); // v-tuple
  o["k"].save(); // v-key
  xs.forEach((s) => s.save()); // v-plain
}
</script>
"#,
            ),
            (
                "store.ts",
                r#"export class Store {
  save(): void {}
}
"#,
            ),
        ],
        checks: &[
            Has("Store.save", "// v-digit", "exact"),
            Has("Store.save", "// v-plain", "exact"),
            Has("Store.save", "// v-tuple", "exact"),
            Has("Store.save", "// v-key", "exact"),
        ],
    },
    Case {
        lang: "ts-readonly-receiver",
        files: &[(
            "ro.ts",
            r#"export class Store { save(): void {} }
export class Other { save(): void {} }
type Mapped<T> = { [K in keyof T]: T[K] };
export function ro(x: Readonly<Store>, p: Partial<Store>, n: NonNullable<Store>, m: Mapped<Store>): void {
  x.save(); // u-readonly
  p.save(); // u-partial
  n.save(); // u-nonnull
  m.save(); // u-mapped
}
"#,
        )],
        checks: &[
            Has("Store.save", "// u-readonly", "exact"),
            Has("Store.save", "// u-partial", "exact"),
            Has("Store.save", "// u-nonnull", "exact"),
            Has("Store.save", "// u-mapped", "probable"),
            Not("Other.save", "// u-readonly", ""),
        ],
    },
    Case {
        lang: "ts-free-fn-import-origin",
        files: &[
            (
                "svc.ts",
                r#"export class Item { run(): void {} }
export class Other { run(): void {} }
"#,
            ),
            (
                "a.ts",
                r#"import { Item } from "./svc";
export function first<T>(xs: T[]): T { return xs[0]; }
export function pick(x: string): Item;
export function pick(x: number): Item;
export function pick(x: any): any { return x; }
"#,
            ),
            (
                "b.ts",
                r#"import { Item, Other } from "./svc";
// run
export function first<T>(xs: T[]): Other { return new Other(); }
export function pick(x: string): Other;
export function pick(x: number): Item;
export function pick(x: any): any { return x; }
"#,
            ),
            (
                "use.ts",
                r#"import { first, pick } from "./a";
import { first as head } from "./a";
import { Item } from "./svc";
export function go(items: Item[]) {
  first(items).run(); // generic
  pick("a").run(); // overload
  head(items).run(); // renamed
}
"#,
            ),
        ],
        checks: &[
            Has("Item.run", "// generic", "exact: Item"),
            Not("Other.run", "// generic", ""),
            Not("Other.run", "// overload", ""),
            Has("Item.run", "// overload", "exact: Item"),
            Has("Item.run", "// renamed", "exact: Item"),
        ],
    },
    Case {
        lang: "ts-overload-bare-implementation",
        files: &[(
            "s.ts",
            r#"interface HasA { a: number }
interface HasB { b: number }
export class C { b = 1 }
export class RA { run(): void {} }
export class RB { run(): void {} }
export function f(x: HasA): RA;
export function f(x: HasB): RB;
export function f(x: any) { return x; }
export function g(x: HasA): RA;
export function g(x: HasB): RB;
export function g(x: any): any { return x; }
export function k() {
  f(new C()).run(); // impl-bare
  g(new C()).run(); // impl-typed
}
"#,
        )],
        checks: &[
            Not("RA.run", "// impl-bare", ""),
            Has("RB.run", "// impl-bare", "exact"),
            Not("RA.run", "// impl-typed", ""),
            Has("RB.run", "// impl-typed", "exact"),
        ],
    },
    Case {
        lang: "ts-structure-compares-results-and-private-fields",
        files: &[(
            "a.ts",
            r#"interface Num { size: number; val(): number }
interface Source<T> { get(k: string): T }
class Fits { size = 1; val(): number { return 1; } }
class Text { size = 1; val(): string { return "a"; } }
class Later { size = 1; async val(): Promise<number> { return 1; } }
class Hidden { private size = 1; val(): number { return 1; } }
class Param { constructor(private size: number) {} val(): number { return 1; } }
class Job { get(k: string): string { return k; } }
class Bag { get<T>(k: string): T { return k as T; } }
function v1(n: Num) { return n.val(); } // s-num
function v2(r: Source<number>) { return r.get("a"); } // s-number
function v3(r: Source<string>) { return r.get("a"); } // s-string
"#,
        )],
        checks: &[
            Has("Fits.val", "// s-num", "hierarchy: Num by structure"),
            Not("Text.val", "// s-num", ""),
            Not("Later.val", "// s-num", ""),
            Not("Hidden.val", "// s-num", ""),
            Not("Param.val", "// s-num", ""),
            Not("Job.get", "// s-number", ""),
            Has("Job.get", "// s-string", "hierarchy: Source by structure"),
            Has("Bag.get", "// s-number", "hierarchy: Source by structure"),
        ],
    },
    Case {
        lang: "js-local-and-package-names-are-not-the-queried",
        files: &[
            (
                "lib/fetch-data.js",
                r#"async function fetchData(q) { return q; }
module.exports = fetchData;
"#,
            ),
            (
                "ctl.js",
                r#"const fetchData = require('./lib/fetch-data');
function run() { return wrap(fetchData); } // required
module.exports = run;
"#,
            ),
            (
                "lib/index.js",
                "module.exports = { fetchData: require('./fetch-data') };\n",
            ),
            (
                "page.js",
                r#"const data = require('./lib/index');
data.fetchData(1); // through an index
"#,
            ),
            (
                "other.js",
                r#"function b() { const fetchData = {}; return use(fetchData); } // local object
const errors = require('@some/errors');
function f() { throw new errors.NotFoundError('x'); } // package class
function post() {}
function show({ post }) { return use(post); } // destructured parameter
"#,
            ),
            (
                "t.test.js",
                r#"class NotFoundError extends Error {}
it('x', () => { throw new NotFoundError('y'); }); // own class
"#,
            ),
        ],
        checks: &[
            Has("fetchData", "// required", "exact: function ref"),
            Has("fetchData", "// through an index", "exact"),
            Not("fetchData", "// local object", ""),
            Not("NotFoundError", "// package class", "exact"),
            Not("post", "// destructured parameter", ""),
            InTests("NotFoundError", "// own class"),
        ],
    },
    Case {
        lang: "js-function-expressions-are-definitions",
        files: &[
            (
                "a.js",
                r#"const f1 = function () { return 1; };
const obj = {};
obj.m1 = function () { return f1(); }; // in m1
function K() {}
K.stat = function stat() {};
function outer() {
  const inner = (x) => x + 1;
  return inner(2); // nested arrow
}
obj.m1(); // member
K.stat(); // static
const app = function () { app.run(); }; // members mixed in
"#,
            ),
            (
                "b.js",
                r#"module.exports = function bmain(req) { return helper(req); }; // in bmain
function helper(x) { return x; }
"#,
            ),
            (
                "api.js",
                "module.exports = class Api { go() {} };\nconst proto = { run() {} };\n",
            ),
            (
                "c.js",
                r#"const bmain = require('./b');
const Api = require('./api');
bmain(1); // required fn
new Api().go(); // required class
"#,
            ),
        ],
        checks: &[
            Def("f1", "const f1 = function"),
            Has("f1", "// in m1", "exact"),
            Def("m1", "obj.m1 = function"),
            Has("m1", "// member", "exact"),
            Has("K.stat", "// static", "exact"),
            Has("run", "// members mixed in", "unresolved"),
            Def("inner", "const inner"),
            Has("inner", "// nested arrow", "exact"),
            Def("bmain", "module.exports = function bmain"),
            Has("bmain", "// required fn", "exact"),
            Has("helper", "// in bmain", "exact"),
            Def("Api", "type Api"),
            Has("Api.go", "// required class", "exact"),
        ],
    },
    Case {
        lang: "js-inline-module-exports-members",
        files: &[
            (
                "m.js",
                "module.exports = {\n  go() {},\n  stop: function () {},\n  halt: () => 1\n};\n",
            ),
            (
                "use.js",
                r#"const m = require('./m');
const { go } = require('./m');
m.go(); // method
m.stop(); // function
m.halt(); // arrow
go(); // destructured
"#,
            ),
            ("n.js", "module.exports = { go() {} };\n"),
        ],
        checks: &[
            Has("go", "// method", "exact"),
            Has("go", "// destructured", "exact"),
            Has("stop", "// function", "exact"),
            Has("halt", "// arrow", "exact"),
        ],
    },
    Case {
        lang: "js-variable-assigned-later",
        files: &[
            (
                "svc.js",
                "class Svc { handle() {} }\nmodule.exports = Svc;\n",
            ),
            (
                "s.test.js",
                r#"const Svc = require('./svc');
describe('s', () => {
  let service;
  beforeEach(() => { service = new Svc(); });
  it('a', () => { service.handle(); }); // hook
});
"#,
            ),
            (
                "lazy.js",
                r#"const Svc = require('./svc');
let one = null;
function init() { one = new Svc(); }
function use() { one.handle(); } // module variable
"#,
            ),
        ],
        checks: &[
            InTests("Svc.handle", "// hook"),
            Has("Svc.handle", "// module variable", "exact"),
        ],
    },
    Case {
        lang: "js-calls-in-fields-defaults-and-bound-methods",
        files: &[(
            "p.js",
            r#"function pick() { return 1; }
class Page {
  constructor() { this.onLoad = this.onLoad.bind(this); } // bound
  onLoad() {}
  label() {}
  show = () => { this.label(); }; // arrow field
  size(n = pick()) { return n; } // default value
}
"#,
        )],
        checks: &[
            Has("Page.onLoad", "// bound", "exact"),
            Has("Page.label", "// arrow field", "exact"),
            Has("pick", "// default value", "exact"),
        ],
    },
    Case {
        lang: "js-class-used-as-a-value",
        files: &[
            (
                "page.jsx",
                "export default class SigninPage { render() {} }\n",
            ),
            (
                "app.jsx",
                r#"import SigninPage from './page';
import { Other } from 'pkg';
export const pages = { signin: SigninPage }; // in an object
export const App = () => <SigninPage a="1" />; // element
register(SigninPage); // argument
export const is = (x) => x instanceof SigninPage; // instanceof
"#,
            ),
            (
                "pkg.jsx",
                "import { SigninPage } from 'pkg';\nexport const A = () => <SigninPage />; // package element\n",
            ),
        ],
        checks: &[
            Has("SigninPage", "// in an object", "exact"),
            Has("SigninPage", "// element", "exact"),
            Has("SigninPage", "// argument", "exact"),
            Has("SigninPage", "// instanceof", "exact"),
            Not("SigninPage", "// package element", "exact"),
        ],
    },
    Case {
        lang: "js-variable-reads-beside-a-function-of-the-name",
        files: &[
            (
                "app.js",
                "const app = {};\napp.path = function path() { return 1; };\nmodule.exports = app;\n",
            ),
            (
                "util.js",
                "function labs() {}\nmodule.exports = { labs };\n",
            ),
            (
                "res.js",
                r#"var path = require('path');
var labs = require('@pkg/labs');
exports.ext = path.extname('a.b'); // v-member
register(path); // v-argument
register(labs); // v-package
"#,
            ),
            (
                "page.js",
                "function f(path) { return path.x; } // v-parameter\n",
            ),
        ],
        checks: &[
            Has("path", "// v-member", "exact: read (same file)"),
            Has("path", "// v-argument", "exact: read (same file)"),
            Has("labs", "// v-package", "exact: read (same file)"),
            Not("path", "// v-parameter", ""),
            Not("util.js labs", "// v-package", ""),
        ],
    },
    Case {
        lang: "js-package-value-is-no-const-object",
        files: &[
            (
                "a.js",
                "const labs = { isSet: () => true };\nmodule.exports = labs;\nlabs.isSet(); // o-own\n",
            ),
            (
                "b.js",
                "const labs = require('@pkg/labs');\nlabs.isSet(); // o-package\n",
            ),
            (
                "labs.ts",
                "export function isSet(x: string) { return x; }\n",
            ),
            (
                "c.ts",
                "import * as labs from './labs';\nexport const u = labs.isSet('x'); // o-module\n",
            ),
        ],
        checks: &[
            Has("a.js labs", "// o-own", "exact"),
            Not("a.js labs", "// o-package", ""),
            Not("a.js labs", "// o-module", ""),
        ],
    },
    Case {
        lang: "js-module-value-through-a-chain",
        files: &[
            (
                "tool.js",
                "var tool = exports = module.exports = {};\ntool.fix = function () { return 1; };\n",
            ),
            (
                "use.js",
                "const tool = require('./tool');\ntool.fix(); // c-call\n",
            ),
            (
                "pkg.js",
                "const tool = require('@pkg/tool');\ntool.fix(); // c-package\n",
            ),
        ],
        checks: &[
            Has("fix", "// c-call", "exact"),
            Not("fix", "// c-package", "exact"),
        ],
    },
    Case {
        lang: "vue-script-setup-state",
        files: &[
            (
                "src/stores/counter.ts",
                r#"export class CounterApi { increment(by: number) { return by; } reset() {} }
export const api = new CounterApi();
export function useApi(): CounterApi { return api; }
"#,
            ),
            (
                "src/components/Counter.vue",
                r#"<template><button @click="inc">{{ n }}</button></template>
<script setup lang="ts">
import { ref } from 'vue';
import { useApi, api } from '../stores/counter';
const n = ref(0);
const a = useApi();
function inc() {
  n.value = a.increment(1);
  api.reset();
}
</script>
"#,
            ),
        ],
        checks: &[
            Has("CounterApi.increment", "a.increment(1)", "exact"),
            Has("CounterApi.reset", "api.reset()", "exact"),
            Not("CounterApi.reset", "a.increment(1)", ""),
        ],
    },
    Case {
        lang: "python-loop-variable-shadows",
        files: &[
            (
                "pkg/__init__.py",
                r#"class Repo:
    def save(self, n):
        pass

class Other:
    def save(self, n):
        pass
"#,
            ),
            (
                "main.py",
                r#"from pkg import Repo, Other

def go():
    r = Repo()
    r.save(1)
    for r in [Other()]:
        r.save(3)
"#,
            ),
        ],
        checks: &[
            Has("Repo.save", "r.save(1)", "exact"),
            Not("Repo.save", "r.save(3)", ""),
            Has("Other.save", "r.save(3)", "exact"),
        ],
    },
    Case {
        lang: "python-union-annotation",
        files: &[(
            "m.py",
            r#"from typing import Optional, Union

class Mail:
    def render(self):
        return "Mail"

class Pdf:
    def render(self):
        return "Pdf"

class Other:
    def render(self):
        return "Other"

class Job:
    item: Mail | Pdf

    def go(self):
        self.item.render()  # u-field

def new(a: Mail | Pdf):
    a.render()  # u-param

def old(b: Optional[Union[Mail, Pdf]]):
    b.render()  # u-optional

def one(c: Mail | None):
    c.render()  # u-none

def local(d: Mail | Pdf):
    e = d
    e.render()  # u-local
"#,
        )],
        checks: &[
            Has("Mail.render", "# u-param", "probable"),
            Has("Mail.render", "# u-param", "one of Mail | Pdf"),
            Not("Mail.render", "# u-param", "exact"),
            Has("Pdf.render", "# u-param", "one of Mail | Pdf"),
            Has("Mail.render", "# u-optional", "one of Mail | Pdf"),
            Has("Pdf.render", "# u-optional", "one of Mail | Pdf"),
            Has("Pdf.render", "# u-field", "one of Mail | Pdf"),
            Has("Mail.render", "# u-none", "exact"),
            Not("Pdf.render", "# u-none", ""),
            Not("Other.render", "# u-", ""),
        ],
    },
    Case {
        lang: "python-unknown-chain-is-not-a-guess",
        files: &[
            (
                "models.py",
                "from django.db import models\n\nclass Doc(models.Model):\n    def label(self):\n        return \"Doc\"\n",
            ),
            (
                "views.py",
                r#"class Page:
    def label(self):
        return "Page"

class PageView:
    def get(self, request) -> Page:
        return Page()
"#,
            ),
            (
                "use.py",
                r#"from models import Doc

def get():
    d = Doc.objects.get(pk=1)
    d.label()  # g-local

def direct():
    Doc.objects.get(pk=1).label()  # g-direct
"#,
            ),
        ],
        checks: &[Not("Page.label", "# g-", ""), Out("Doc.label", "use.py")],
    },
    Case {
        lang: "python-property-reads",
        files: &[(
            "m.py",
            r#"from functools import cached_property

class Part:
    def cut(self):
        pass

class Doc:
    @property
    def path(self) -> str:
        return "x"

    @path.setter
    def path(self, v):
        pass

    @cached_property
    def part(self) -> Part:
        return Part()

    def show(self):
        return self.path  # p-self

class Other:
    path: str = ""

def use(d: Doc, o: Other):
    print(d.path)  # p-param
    print(o.path)  # p-other
    d.part.cut()  # p-chain
"#,
        )],
        checks: &[
            Has("Doc.path", "# p-self", "exact"),
            Has("Doc.path", "# p-param", "exact"),
            Not("Doc.path", "# p-other", ""),
            Has("Doc.part", "# p-chain", "exact"),
            Has("Part.cut", "# p-chain", "exact"),
        ],
    },
    Case {
        lang: "python-renamed-import-calls",
        files: &[
            (
                "pkg/__init__.py",
                "from .loader import load as load_config\nfrom .loader import dump\n",
            ),
            (
                "pkg/loader.py",
                "def load(path):\n    return path\n\ndef dump(path):\n    return path\n",
            ),
            (
                "use.py",
                r#"import pkg
from pkg import dump, load_config
from pkg import dump as write
from elsewhere import load_config as foreign

def run():
    load_config("a")  # i-name
    pkg.load_config("b")  # i-module
    dump("c")  # i-same
    write("e")  # i-renamed
    foreign("f")  # i-foreign
"#,
            ),
        ],
        checks: &[
            Has("load", "# i-name", "call (import pkg)"),
            Has("load", "# i-module", "call"),
            Has("dump", "# i-same", "exact"),
            Has("dump", "# i-renamed", "call (import pkg)"),
            Not("load", "# i-foreign", ""),
        ],
    },
    Case {
        lang: "python-function-and-class-as-value",
        files: &[
            (
                "m.py",
                r#"class StoreError(Exception):
    pass

class Repo:
    pass

def job():
    raise StoreError("x")

TABLE = {"job": job}  # v-dict
"#,
            ),
            (
                "use.py",
                r#"from m import job, Repo, StoreError

def submit(f):
    f()

def run(x):
    submit(job)  # v-arg
    if isinstance(x, Repo):  # v-isinstance
        pass
    try:
        pass
    except StoreError:  # v-except
        pass

def shadow(job):
    submit(job)  # v-shadow
"#,
            ),
        ],
        checks: &[
            Has("job", "# v-dict", "reference (same file)"),
            Has("job", "# v-arg", "reference (import m)"),
            Not("job", "# v-shadow", ""),
            Has("Repo", "# v-isinstance", "reference"),
            Has("StoreError", "# v-except", "reference"),
        ],
    },
    Case {
        lang: "python-pytest-fixtures",
        files: &[
            (
                "conftest.py",
                "import pytest\n\n@pytest.fixture\ndef store():\n    return 1\n",
            ),
            (
                "sub/conftest.py",
                "import pytest\n\n@pytest.fixture()\ndef store():\n    return 2\n",
            ),
            (
                "test_a.py",
                r#"import pytest

def test_param(store):  # f-param
    assert store

@pytest.mark.usefixtures("store")  # f-mark
def test_mark():
    pass

def helper(store):  # f-helper
    return store
"#,
            ),
            (
                "sub/test_b.py",
                "def test_near(store):  # f-near\n    assert store\n",
            ),
        ],
        checks: &[
            Has("store", "# f-param", "probable: pytest fixture"),
            Has("store", "# f-mark", "probable: pytest fixture"),
            Has("store", "# f-near", "probable: pytest fixture"),
            Not("store", "# f-helper", ""),
        ],
    },
    Case {
        lang: "python-dataclass-keywords",
        files: &[(
            "m.py",
            r#"from dataclasses import dataclass, replace

@dataclass
class Overrides:
    title: str = ""
    asn: int = 0

@dataclass
class Other:
    asn: int = 0

class Own:
    asn: int = 0

    def __init__(self, asn):
        pass

def build():
    o = Overrides(title="a", asn=1)  # k-new
    replace(o, asn=2)  # k-replace
    Other(asn=3)  # k-other
    Own(asn=4)  # k-own
    match o:
        case Overrides(asn=n):  # k-match
            print(n)
"#,
        )],
        checks: &[
            Has("Overrides.asn", "# k-new", "keyword: Overrides"),
            Has("Overrides.asn", "# k-replace", "Overrides"),
            Has("Overrides.asn", "# k-match", "Overrides"),
            Not("Overrides.asn", "# k-other", ""),
            Not("Own.asn", "# k-own", ""),
        ],
    },
    Case {
        lang: "python-names-bound-by-walrus-case-except-and-local-import",
        files: &[
            ("deep.py", "def helper():\n    pass\n"),
            ("other.py", "def helper():\n    pass\n"),
            (
                "use.py",
                r#"from deep import helper

def walrus(q):
    if (helper := q.get()):
        return [helper]  # n-walrus

def matched(q):
    match q:
        case {"a": helper}:
            return [helper]  # n-case
        case helper.X:
            return 1

def star(q):
    match q:
        case [1, *helper] | helper:
            return [helper]  # n-star

def caught():
    try:
        pass
    except ValueError as helper:
        pass
    return [helper]  # n-except

def plain():
    return [helper]  # n-plain

def nested():
    def helper():
        pass
"#,
            ),
            (
                "late.py",
                r#"def first():
    from deep import helper
    return [helper]  # n-first

def second():
    from other import helper
    return [helper]  # n-second
"#,
            ),
        ],
        checks: &[
            Not("deep.py helper", "# n-walrus", ""),
            Not("deep.py helper", "# n-case", ""),
            Not("deep.py helper", "# n-star", ""),
            Not("deep.py helper", "# n-except", ""),
            Has("deep.py helper", "# n-plain", "exact: reference"),
            Has("deep.py helper", "# n-first", "probable: reference"),
            Not("deep.py helper", "# n-second", "exact"),
        ],
    },
    Case {
        lang: "python-fixtures-only-where-pytest-gives-them",
        files: &[
            (
                "conftest.py",
                "import pytest\n\n@pytest.fixture\ndef store():\n    return 1\n",
            ),
            (
                "app.py",
                "def test_connection(store):  # p-program\n    return store\n",
            ),
            (
                "test_a.py",
                r#"import pytest

@pytest.mark.parametrize("n, store", [(1, 2)])
def test_values(n, store):  # p-values
    assert store

@pytest.mark.parametrize("store", [1], indirect=True)
def test_indirect(store):  # p-indirect
    assert store

class TestX:
    @pytest.fixture
    def store(self):
        return 2

    def test_in(self, store):  # p-class
        assert store
"#,
            ),
        ],
        checks: &[
            Not("store", "# p-program", ""),
            Not("store", "# p-values", ""),
            Has("store", "# p-indirect", "probable: pytest fixture"),
            Has("store", "# p-class", "probable: pytest fixture"),
            Not("conftest.py store", "# p-class", ""),
        ],
    },
    Case {
        lang: "blind-agreement-and-sibling",
        files: &[
            (
                "Mailer.java",
                r#"public class Mailer { public Receipt send(String msg) { return new Receipt(); } }
"#,
            ),
            (
                "Receipt.java",
                r#"public class Receipt { public String body() { return ""; } }
"#,
            ),
            (
                "Use.java",
                r#"public class Use {
  void go() {
    externalClient().send("x").body();
    new Mailer().send("y").body();
  }
}
"#,
            ),
            (
                "Shape.java",
                r#"sealed interface Shape permits Circle, Square { double area(); }
record Circle(double r) implements Shape { public double area() { return r; } }
record Square(double s) implements Shape { public double area() { return s; } }
class B {
  void m(Square sq, Circle c) {
    sq.area();
    c.area();
  }
}
"#,
            ),
        ],
        checks: &[
            Has(
                "Receipt.body",
                "externalClient().send(\"x\").body()",
                "probable",
            ),
            Not(
                "Receipt.body",
                "externalClient().send(\"x\").body()",
                "exact",
            ),
            Has("Receipt.body", "new Mailer().send(\"y\").body()", "exact"),
            Has("Circle.area", "c.area()", "exact"),
            Not("Circle.area", "sq.area()", ""),
        ],
    },
    Case {
        lang: "angular-template-owner-by-template-url",
        files: &[
            (
                "src/app/xray/x-ray-page.component.ts",
                "import { Component } from '@angular/core';\n@Component({\n  selector: 'gf-x-ray-page',\n  templateUrl: './x-ray-page.component.html'\n})\nexport class GfXRayPageComponent {\n  isLoading = false;\n  ready = true;\n  total = 0;\n  price = 1;\n  onRulesUpdated(event: any) { }\n}\n",
            ),
            (
                "src/app/xray/x-ray-page.component.html",
                "<gf-rules (rulesUpdated)=\"onRulesUpdated($event)\"></gf-rules>\n@if (!isLoading && ready) { <i>x</i> }\n@let total = price * 2;\n<b>{{ total }}</b>\n<input #isLoading /> {{ isLoading.value }}\n",
            ),
            (
                "src/app/card/user-card.ts",
                "import { Component } from '@angular/core';\n@Component({ selector: 'app-user-card', templateUrl: './user-card.html' })\nexport class UserCard {\n  name = '';\n  save(a: number) { }\n}\n",
            ),
            (
                "src/app/card/user-card.html",
                "<button (click)=\"save(1)\">{{ name }}</button>\n",
            ),
            (
                "src/app/home/home-summary.component.ts",
                "import { Component } from '@angular/core';\n@Component({ selector: 'gf-home-summary', templateUrl: 'home-summary.html' })\nexport class GfHomeSummaryComponent {\n  update() { }\n}\n",
            ),
            (
                "src/app/home/home-summary.html",
                "<a (click)=\"update()\">u</a>\n",
            ),
            (
                "src/app/shared/a.component.ts",
                "import { Component } from '@angular/core';\n@Component({ selector: 'app-a', templateUrl: './list.component.html' })\nexport class AComponent { reload() { } }\n",
            ),
            (
                "src/app/shared/b.component.ts",
                "import { Component } from '@angular/core';\n@Component({ selector: 'app-b', templateUrl: './list.component.html' })\nexport class BComponent { reload() { } }\n",
            ),
            (
                "src/app/shared/list.component.html",
                "<button (click)=\"reload()\">x</button>\n",
            ),
            (
                "src/app/inh/base.ts",
                "export abstract class BasePage { refresh(n: number) { } }\n",
            ),
            (
                "src/app/inh/detail.page.ts",
                "import { Component } from '@angular/core';\nimport { BasePage } from './base';\n@Component({ selector: 'app-detail', templateUrl: './detail.page.html' })\nexport class GfDetailPage extends BasePage { }\n",
            ),
            (
                "src/app/inh/detail.page.html",
                "<ion-button (click)=\"refresh(2)\">r</ion-button>\n",
            ),
        ],
        checks: &[
            // The class is the one whose `templateUrl` names the file, not its file name's.
            Has(
                "GfXRayPageComponent.onRulesUpdated",
                "onRulesUpdated($event)",
                "exact: GfXRayPageComponent",
            ),
            Has(
                "onRulesUpdated",
                "onRulesUpdated($event)",
                "in `GfXRayPageComponent`",
            ),
            // `&&` ends the grammar's text node; the `@if` condition reads on past it.
            Has(
                "GfXRayPageComponent.ready",
                "@if (!isLoading && ready)",
                "exact",
            ),
            Has("GfXRayPageComponent.isLoading", "@if (!isLoading", "exact"),
            Has("GfXRayPageComponent.price", "@let total = price", "exact"),
            // `#isLoading` and `@let total` shadow the members.
            Not("GfXRayPageComponent.isLoading", "isLoading.value", ""),
            Not("GfXRayPageComponent.total", "{{ total }}", ""),
            // New-style file names: `user-card.html` of `user-card.ts` or `.component.ts`.
            Has("UserCard.save", "save(1)", "exact: UserCard"),
            Has("UserCard.name", "{{ name }}", "exact: UserCard"),
            Has(
                "GfHomeSummaryComponent.update",
                "update()",
                "exact: GfHomeSummaryComponent",
            ),
            // A shared template is each owner's.
            Has("AComponent.reload", "reload()", "exact: AComponent"),
            Has("BComponent.reload", "reload()", "exact: BComponent"),
            // An inherited member called from the template is the base's.
            Has("BasePage.refresh", "refresh(2)", "GfDetailPage"),
        ],
    },
    // C#: the call binds to the best of all overloads (§12.6.4), not to every one it can take.
    Case {
        lang: "vue-component-state-is-its-own",
        files: &[
            (
                "src/Login.vue",
                r##"<script setup lang="ts">
import { ref } from 'vue'
const errors = ref<string[]>([])
function submit() { errors.value = ['x'] }
</script>
<template><form id="l" @submit="submit">{{ errors }}</form></template>
"##,
            ),
            (
                "src/Settings.vue",
                r##"<script setup lang="ts">
const { submit, errors } = defineProps<{ submit: () => void; errors: string[] }>()
</script>
<template><form id="s" @submit="submit">{{ errors }}</form></template>
"##,
            ),
            (
                "src/Hides.vue",
                r##"<script setup lang="ts">
const { ...props } = defineProps<{ submit: string; errors: string }>()
const { errors } = useThing(props)
const submit = useThing(props)
</script>
<template><form id="h" @submit="submit">{{ errors }}</form></template>
"##,
            ),
            (
                "src/Box.vue",
                "<template><b v-for=\"box in boxes\">{{ box.errors }}</b></template>\n",
            ),
            (
                "src/Plain.vue",
                r##"<template><form id="p" @submit="submit">{{ errors }}</form></template>
"##,
            ),
        ],
        checks: &[
            // Another component's state is out of sight.
            Has("src/Login.vue submit", "id=\"l\"", "exact"),
            Not("src/Login.vue submit", "id=\"s\"", ""),
            Not("src/Login.vue submit", "id=\"p\"", ""),
            // A variable is no member, though a prop of the name is one.
            Not("src/Login.vue errors", "box.errors", ""),
            // The script's own name hides the prop.
            Not("Hides.submit", "id=\"h\"", ""),
            Not("Hides.errors", "id=\"h\"", ""),
            Has("Settings.submit", "id=\"s\"", "exact"),
            Not("Settings.submit", "id=\"l\"", ""),
        ],
    },
    Case {
        lang: "vue-component-named-by-its-file",
        files: &[
            (
                "app.vue",
                r##"<template><UserCard name="Ada" /><CommonDropdownItem /></template>
"##,
            ),
            (
                "components/common/UserCard.vue",
                r##"<script setup lang="ts">
defineProps<{ name: string }>()
</script>
<template><p>{{ name }}</p></template>
"##,
            ),
            (
                "components/common/dropdown/DropdownItem.vue",
                r##"<template><p>x</p></template>
"##,
            ),
        ],
        checks: &[
            // No import and no other mention of the name: Nuxt registers the files.
            Def("UserCard", "component UserCard (UserCard.vue)"),
            Has("UserCard", "<UserCard name", "exact"),
            Def(
                "CommonDropdownItem",
                "component CommonDropdownItem (DropdownItem.vue)",
            ),
            Has("CommonDropdownItem", "<CommonDropdownItem />", "exact"),
        ],
    },
    Case {
        lang: "angular-class-uses",
        files: &[
            (
                "src/if-admin.directive.ts",
                r##"import { Directive, Input } from '@angular/core';
@Directive({ selector: '[ifAdmin]', standalone: true })
export class IfAdminDirective {
  @Input() set ifAdmin(on: boolean) {}
}
"##,
            ),
            (
                "src/money.pipe.ts",
                r##"import { Pipe, PipeTransform } from '@angular/core';
@Pipe({ name: 'money', standalone: true })
export class MoneyPipe implements PipeTransform {
  transform(value: number): string { return value + ' EUR'; }
}
"##,
            ),
            (
                "src/util.ts",
                "export function money(n: number) { return n }\nexport const one = () => money(1)\n",
            ),
            (
                "src/cart.service.ts",
                r##"import { Injectable } from '@angular/core';
@Injectable({ providedIn: 'root' })
export class CartService { add() {} }
"##,
            ),
            (
                "src/app.routes.ts",
                r##"export const routes = [
  { path: 'shop', loadComponent: () => import('./shop.component') },
];
"##,
            ),
            (
                "src/shop.component.html",
                r##"<p *ifAdmin="true">{{ total | money }}</p>
"##,
            ),
            (
                "src/shop.component.ts",
                r##"import { Component, inject } from '@angular/core';
import { MoneyPipe } from './money.pipe';
import { IfAdminDirective } from './if-admin.directive';
import { CartService } from './cart.service';
@Component({ selector: 'app-shop', templateUrl: './shop.component.html',
  imports: [MoneyPipe, IfAdminDirective] })
export default class ShopComponent {
  total = 3;
  cart = inject(CartService);
}
"##,
            ),
        ],
        checks: &[
            // A class used by its selector, its pipe name, a decorator's list, `inject()` or a route.
            Has("MoneyPipe", "imports: [MoneyPipe", "imports"),
            Has("MoneyPipe", "total | money", "template"),
            // A function named like the pipe is not the class.
            Not("MoneyPipe", "money(1)", ""),
            Has("MoneyPipe.transform", "total | money", "exact"),
            Has("IfAdminDirective", "*ifAdmin=", "template"),
            Has("IfAdminDirective.ifAdmin", "*ifAdmin=", "exact"),
            Has("CartService", "inject(CartService)", "inject"),
            Has("ShopComponent", "import('./shop.component')", "lazy import"),
        ],
    },
    Case {
        lang: "angular-pipe-beside-a-function-of-its-name",
        files: &[
            (
                "src/truncate.pipe.ts",
                r##"import { Pipe, PipeTransform } from '@angular/core';
export function truncate(s: string): string { return s.slice(0, 5); }
@Pipe({ name: 'truncate' })
export class TruncatePipe implements PipeTransform {
  transform(s: string): string { return truncate(s); } // t-own
}
"##,
            ),
            (
                "src/other.ts",
                "import { truncate } from './truncate.pipe';\nexport const t = truncate('abc'); // t-other\n",
            ),
            (
                "src/a.component.html",
                "<p>{{ 'x' | truncate }}</p>\n<b>{{ truncate('y') }}</b>\n",
            ),
        ],
        checks: &[
            Has("TruncatePipe", "| truncate", "exact: template `truncate`"),
            Not("TruncatePipe", "// t-own", ""),
            Not("TruncatePipe", "// t-other", ""),
            Not("TruncatePipe", "truncate('y')", ""),
        ],
    },
    Case {
        lang: "vue-props-by-named-type",
        files: &[
            (
                "src/App.vue",
                r##"<script setup lang="ts">
import Named from './Named.vue'
import Shape from './Shape.vue'
function go(i: number) {}
</script>
<template>
  <Named :count="1" @page-change="go" />
  <Shape v-model:open="x" @page-change="go" />
</template>
"##,
            ),
            (
                "src/Named.vue",
                r##"<script setup lang="ts">
interface Props { count: number; pageSize?: number }
interface Emits { (e: 'page-change', index: number): void }
const props = withDefaults(defineProps<Props>(), { pageSize: 10 })
const emit = defineEmits<Emits>()
</script>
<template><a @click="emit('page-change', 1)">{{ count }}</a></template>
"##,
            ),
            (
                "src/Shape.vue",
                r##"<script setup lang="ts">
const emit = defineEmits<{ 'page-change': [index: number] }>()
const open = defineModel<boolean>('open')
</script>
<template><a>{{ open }}</a></template>
"##,
            ),
        ],
        checks: &[
            Def("Named.count", "count: number"),
            Has("Named.count", "<Named :count", "exact"),
            Has("Named.page-change", "<Named :count", "exact"),
            Not("Named.page-change", "<Shape", ""),
            Has("Shape.page-change", "<Shape", "exact"),
            Has("Shape.open", "<Shape v-model:open", "exact"),
        ],
    },
    Case {
        lang: "vue-composable-returned-locals",
        files: &[
            (
                "src/use-cart.ts",
                r##"import { ref } from 'vue'
export function useCart() {
  const total = ref(0)
  const addItem = (price: number) => { total.value += price }
  return { total, addItem }
}
"##,
            ),
            (
                "src/rows.ts",
                "declare function make(): any\nexport function useRows(items: any[]) {\n  const row = make()\n  items.forEach((row) => row.go())\n  row.save()\n  function inner(row: () => void) { row() }\n  return { row, inner }\n}\n",
            ),
            (
                "src/Cart.vue",
                r##"<script setup lang="ts">
import { useCart } from './use-cart'
const { total, addItem } = useCart()
function double() { addItem(total.value) }
</script>
<template>
  <p @click="addItem(1)">{{ total }}</p>
</template>
"##,
            ),
            (
                "src/other.ts",
                "import { useThing } from 'some-package'\nconst { addItem } = useThing()\nexport function other() { addItem(1) }\n",
            ),
        ],
        checks: &[
            Def("addItem", "const addItem = (price: number)"),
            Def("total", "const total = ref(0)"),
            // A destructured function is followed to its composable; one of a package is not.
            Has("addItem", "function double()", "exact"),
            Has("addItem", "@click=\"addItem(1)\"", "exact"),
            Has("addItem", "function other()", "probable"),
            Has("row", "row.save()", "same file"),
            Not("row", "row.go()", "exact"),
            // A parameter of the name.
            Not("row", "function inner(", ""),
            Has("total", "return { total", "same file"),
        ],
    },
    Case {
        lang: "vue-slot-props-and-loop-variables-end-with-their-element",
        files: &[
            (
                "src/List.vue",
                r##"<script setup lang="ts">
defineProps<{ row: string, close: string }>()
function pick() {}
const items = [1]
</script>
<template>
  <p id="own">{{ row }}</p>
  <Table v-slot="{ row }"><b id="slot">{{ row }}</b></Table>
  <Table><template #cell="{ x: close, y = 1 }">
    <b id="cell">{{ close }}</b></template></Table>
  <Table v-slot="{ pick }">
    <b id="pick" @click="pick()">x</b></Table>
  <i v-for="row in items">
    <b id="loop">{{ row }}</b></i>
  <p id="after" @click="pick()">{{ row }} {{ close }}</p>
</template>
"##,
            ),
            (
                "src/Menu.vue",
                "<script setup lang=\"ts\">\nfunction toggleVisible() {}\n</script>\n<template><slot :toggle-visible=\"toggleVisible\" /></template>\n",
            ),
            (
                "src/More.vue",
                "<template>\n  <Menu v-slot=\"{ toggleVisible }\">\n    <b id=\"handed\" @click=\"toggleVisible\">x</b></Menu>\n</template>\n",
            ),
        ],
        checks: &[
            Has("List.row", "id=\"own\"", "exact: List (own)"),
            Has("List.row", "id=\"after\"", "exact: List (own)"),
            Not("List.row", "id=\"slot\"", ""),
            Not("List.row", "id=\"loop\"", ""),
            Has("row", "id=\"loop\"", "exact"),
            Has("List.close", "id=\"after\"", "exact: List (own)"),
            Not("List.close", "id=\"cell\"", ""),
            Has("pick", "id=\"after\"", "exact"),
            Not("pick", "id=\"pick\"", ""),
            Has("toggleVisible", "id=\"handed\"", "probable: slot prop"),
        ],
    },
    Case {
        lang: "html-id-references",
        files: &[
            (
                "app.js",
                r##"document.getElementById('menu').hidden = true
"##,
            ),
            (
                "index.html",
                r##"<a href="#menu">skip</a>
<button data-target="#menu" onclick="boot()">toggle</button>
<i aria-describedby="hint menu"></i>
<nav id="menu"></nav>
<label for="email">E</label>
<input id="email">
<p class="menu">c</p>
<script>
function boot() { document.getElementById('menu').focus() }
</script>
"##,
            ),
            (
                "other.html",
                r##"<a href="#menu">elsewhere</a>
"##,
            ),
            (
                "hook.html",
                "<a href=\"#save\">s</a>\n<button data-testid=\"save\"></button>\n",
            ),
            (
                "other.js",
                r##"export function email() {}
email()
"##,
            ),
        ],
        checks: &[
            Has("#menu", "href=\"#menu\">skip", "exact: id reference"),
            Has("#menu", "data-target", "exact: id reference"),
            Has("#menu", "aria-describedby", "exact: id reference"),
            Has("#menu", "focus()", "probable"),
            Has("menu", "hidden = true", "probable"),
            // One page has the id, the other may be a part of it.
            Has("#menu", "elsewhere", "probable: id reference"),
            Has("#email", "for=\"email\"", "exact"),
            // The function of the same name is not the element.
            Not("other.js email", "for=\"email\"", ""),
            // A test hook is no id.
            Not("save", "href=\"#save\"", "exact"),
            Has("boot", "onclick", "exact"),
        ],
    },
    Case {
        lang: "csharp-spec-better-member",
        files: &[(
            "P.cs",
            r#"class A {}
class B : A {}
class C : B {}
class Ov
{
    public static void F(object o) {}
    public static void F(A a) {}
    public static void F(B b) {}
}
class Program
{
    static A Make() { return null; }
    static void Main()
    {
        A a = new A(); B b = new B(); C c = new C();
        Ov.F(a);
        Ov.F(b);
        Ov.F(c);
        Ov.F("s");
        A sb = new B();
        Ov.F(sb);
        Ov.F(null);
        Ov.F(Make());
    }
}
"#,
        )],
        checks: &[
            Has("Ov.F(A)", "Ov.F(a);", "exact"),
            Not("Ov.F(object)", "Ov.F(a);", ""),
            Not("Ov.F(B)", "Ov.F(a);", ""),
            Has("Ov.F(B)", "Ov.F(b);", "exact"),
            Not("Ov.F(A)", "Ov.F(b);", ""),
            Has("Ov.F(B)", "Ov.F(c);", "exact"),
            Not("Ov.F(A)", "Ov.F(c);", ""),
            Not("Ov.F(object)", "Ov.F(c);", ""),
            Has("Ov.F(object)", "Ov.F(\"s\");", "exact"),
            Not("Ov.F(A)", "Ov.F(\"s\");", ""),
            Has("Ov.F(A)", "Ov.F(sb);", "exact"),
            Not("Ov.F(B)", "Ov.F(sb);", ""),
            Has("Ov.F(B)", "Ov.F(null);", "exact"),
            Not("Ov.F(A)", "Ov.F(null);", ""),
            Not("Ov.F(object)", "Ov.F(null);", ""),
            Has("Ov.F(A)", "Ov.F(Make());", "exact"),
            Not("Ov.F(B)", "Ov.F(Make());", ""),
        ],
    },
    Case {
        lang: "csharp-spec-better-numeric",
        files: &[(
            "P.cs",
            r#"class Ov
{
    public static void L(int x) {}
    public static void L(long x) {}
    public static void L(double x) {}
    public static void D(long x) {}
    public static void D(double x) {}
}
class Program
{
    static void Main()
    {
        Ov.L(1);
        Ov.L(1L);
        Ov.L(1.0f);
        Ov.D(1);
    }
}
"#,
        )],
        checks: &[
            Has("Ov.L(int)", "Ov.L(1);", "exact"),
            Not("Ov.L(long)", "Ov.L(1);", ""),
            Not("Ov.L(double)", "Ov.L(1);", ""),
            Has("Ov.L(long)", "Ov.L(1L);", "exact"),
            Not("Ov.L(int)", "Ov.L(1L);", ""),
            Has("Ov.L(double)", "Ov.L(1.0f);", "exact"),
            Not("Ov.L(long)", "Ov.L(1.0f);", ""),
            Has("Ov.D(long)", "Ov.D(1);", "exact"),
            Not("Ov.D(double)", "Ov.D(1);", ""),
        ],
    },
    Case {
        lang: "csharp-spec-params-form",
        files: &[(
            "P.cs",
            r#"class Ov
{
    public static void Pa(int x) {}
    public static void Pa(params int[] xs) {}
    public static void Op(int x) {}
    public static void Op(int x, int y = 0) {}
    public static void Nm(int a, int b) {}
    public static void Nm(int a, int c, int d = 0) {}
}
class Program
{
    static void Main()
    {
        Ov.Pa(1);
        Ov.Pa(1, 2);
        Ov.Op(1);
        Ov.Nm(1, c: 2);
    }
}
"#,
        )],
        checks: &[
            Has("Ov.Pa(int)", "Ov.Pa(1);", "exact"),
            Not("Ov.Pa(int[])", "Ov.Pa(1);", ""),
            Has("Ov.Pa(int[])", "Ov.Pa(1, 2);", "exact"),
            Not("Ov.Pa(int)", "Ov.Pa(1, 2);", ""),
            Has("Ov.Op(int)", "Ov.Op(1);", "exact"),
            Not("Ov.Op(int, int)", "Ov.Op(1);", ""),
            Has("Ov.Nm(int, int, int)", "Ov.Nm(1, c: 2);", "exact"),
            Not("Ov.Nm(int, int)", "Ov.Nm(1, c: 2);", ""),
        ],
    },
    Case {
        lang: "csharp-spec-generic-tie",
        files: &[(
            "P.cs",
            r#"using System.Collections.Generic;
class A {}
class Ov
{
    public static void Gn<T>(T t) {}
    public static void Gn(A a) {}
    public static void Gs<T>(T t) {}
    public static void Gs<T>(List<T> t) {}
}
class Program
{
    static void Main()
    {
        A a = new A();
        Ov.Gn(a);
        Ov.Gn(1);
        Ov.Gs(new List<int>());
    }
}
"#,
        )],
        checks: &[
            Has("Ov.Gn(A)", "Ov.Gn(a);", "exact"),
            Not("Ov.Gn<T>(T)", "Ov.Gn(a);", ""),
            Has("Ov.Gn<T>(T)", "Ov.Gn(1);", "exact"),
            Not("Ov.Gn(A)", "Ov.Gn(1);", ""),
            Has("Ov.Gs<T>(List<T>)", "Ov.Gs(new List<int>());", "exact"),
            Not("Ov.Gs<T>(T)", "Ov.Gs(new List<int>());", ""),
        ],
    },
    Case {
        lang: "csharp-spec-private-overload",
        files: &[(
            "P.cs",
            r#"class Priv
{
    void M(int x) {}
    public void M(object x) {}
    public static void SelfCall(Priv p)
    {
        p.M(1); // inside
    }
}
class Bs { public virtual void M(int x) {} public void M(string s) {} }
class Dv : Bs { public override void M(int x) {} }
class Program
{
    static void Main()
    {
        new Priv().M(1); // outside
        Bs q = new Dv();
        q.M(1); // ovr
    }
}
"#,
        )],
        checks: &[
            Has("Priv.M(int)", "// inside", "exact"),
            Not("Priv.M(object)", "// inside", ""),
            Has("Priv.M(object)", "// outside", "exact"),
            Not("Priv.M(int)", "// outside", ""),
            Has("Bs.M(int)", "// ovr", "exact"),
        ],
    },
    Case {
        lang: "csharp-spec-ext-this-type",
        files: &[(
            "P.cs",
            r#"class A {}
class B : A {}
class C : B {}
static class Ext
{
    public static void Hi(this A a) {}
    public static void Hi(this B b) {}
}
class Program
{
    static void Main()
    {
        var a = new A();
        var b = new B();
        var c = new C();
        a.Hi(); // ha
        b.Hi(); // hb
        c.Hi(); // hc
        Ext.Hi(a); // sa
    }
}
"#,
        )],
        checks: &[
            Has("Ext.Hi(A)", "// ha", "exact"),
            Not("Ext.Hi(B)", "// ha", ""),
            Has("Ext.Hi(B)", "// hb", "exact"),
            Not("Ext.Hi(A)", "// hb", ""),
            Has("Ext.Hi(B)", "// hc", ""),
            Not("Ext.Hi(A)", "// hc", ""),
            Has("Ext.Hi(A)", "// sa", "exact"),
            Not("Ext.Hi(B)", "// sa", ""),
        ],
    },
    Case {
        lang: "csharp-spec-ext-instance-wins",
        files: &[(
            "P.cs",
            r#"class A { public void Inst() {} public void Two(int x) {} void Hid() {} }
class B : A {}
static class Ext
{
    public static void Inst(this A a) {}
    public static void Two(this A a) {}
    public static void Hid(this A a) {}
}
class Program
{
    static void Main()
    {
        var a = new A();
        var b = new B();
        a.Inst(); // inst
        b.Inst(); // binst
        a.Two(); // two
        a.Hid(); // hid
    }
}
"#,
        )],
        checks: &[
            Not("Ext.Inst", "// inst", ""),
            Has("A.Inst", "// inst", "exact"),
            Not("Ext.Inst", "// binst", ""),
            Has("Ext.Two", "// two", "exact"),
            Has("Ext.Hid", "// hid", "exact"),
        ],
    },
    Case {
        lang: "csharp-spec-ext-nearest-namespace",
        files: &[
            (
                "Far.cs",
                r#"namespace Far
{
    public static class FarExt { public static void Near(this A a) {} }
}
"#,
            ),
            (
                "P.cs",
                r#"using Far;
public class A {}
namespace Other
{
    class User { public void Run() { new A().Near(); } } // far
}
namespace Scope
{
    static class NearExt { public static void Near(this A a) {} }
    class Caller { public void Run() { new A().Near(); } } // near
}
"#,
            ),
        ],
        checks: &[
            Not("FarExt.Near", "// near", ""),
            Has("NearExt.Near", "// near", "exact"),
            Has("FarExt.Near", "// far", "exact"),
        ],
    },
    Case {
        lang: "csharp-spec-ext-literal-receiver",
        files: &[(
            "P.cs",
            r#"static class Ext
{
    public static void Prim(this int x) {}
    public static void OnObj(this object o) {}
    public static void Str(this string s) {}
}
class Program
{
    static void Main()
    {
        5.Prim(); // prim
        "s".OnObj(); // onobj
        "s".Str(); // str
    }
}
"#,
        )],
        checks: &[
            Has("Ext.Prim", "// prim", "exact: extension on int"),
            Has("Ext.OnObj", "// onobj", "exact: extension on string"),
            Has("Ext.Str", "// str", "exact"),
        ],
    },
    Case {
        lang: "csharp-spec-using-static-member",
        files: &[(
            "P.cs",
            r#"using static Util.Kind;
class Program
{
    static void Main()
    {
        Red.Ext(); // red
    }
}
namespace Util
{
    public enum Kind { Red, Green }
    public static class Statics { public static void Ext(this Kind k) {} }
}
"#,
        )],
        checks: &[Has("Statics.Ext", "// red", "exact: extension on Kind")],
    },
    Case {
        lang: "csharp-spec-nested-type-name",
        files: &[
            ("Dup.cs", "class Dup { public void M() {} }\n"),
            (
                "P.cs",
                r#"class Outer
{
    class Dup { public void M() {} }
    public void Nest()
    {
        new Dup().M(); // nested
        new global::Dup().M(); // global
        Dup d = new Dup();
        d.M(); // local
    }
    void Par(Dup p) { p.M(); } // param
}
class Other
{
    public void Use() { new Dup().M(); } // outside
}
"#,
            ),
        ],
        checks: &[
            Has("Outer.Dup.M", "// nested", "exact"),
            Not("Dup.cs Dup.M", "// nested", ""),
            Has("Dup.cs Dup.M", "// global", "exact"),
            Not("Outer.Dup.M", "// global", ""),
            Has("Outer.Dup.M", "// local", "exact"),
            Not("Dup.cs Dup.M", "// local", ""),
            Has("Outer.Dup.M", "// param", "exact"),
            Has("Dup.cs Dup.M", "// outside", "exact"),
            Not("Outer.Dup.M", "// outside", ""),
        ],
    },
    Case {
        lang: "csharp-spec-namespace-scopes",
        files: &[(
            "P.cs",
            r#"namespace Alpha
{
    public class Widget { public void M() {} }
}
namespace Beta
{
    public class Widget { public void M() {} }
}
namespace Beta.Deep
{
    public class Widget { public void M() {} }
    public class UsesInner { public void Run() { new Widget().M(); } } // deep
}
namespace Beta
{
    public class UsesParent { public void Run() { new Widget().M(); } } // beta
    public class Typed { public void Run(Widget p) { Widget w = p; w.M(); p.M(); } } // typed
}
namespace Delta
{
    using Alpha;
    public class Widget { public void M() {} }
    public class UsesOwn { public void Run() { new Widget().M(); } } // delta
}
"#,
        )],
        checks: &[
            Has("Beta.Widget.M", "// beta", "exact"),
            Not("Alpha.Widget.M", "// beta", ""),
            Not("Beta.Deep.Widget.M", "// beta", ""),
            Has("Beta.Deep.Widget.M", "// deep", "exact"),
            Not("Beta.Widget.M", "// deep", ""),
            Has("Delta.Widget.M", "// delta", "exact"),
            Not("Alpha.Widget.M", "// delta", ""),
            Has("Beta.Widget.M", "// typed", "exact"),
            Not("Alpha.Widget.M", "// typed", ""),
        ],
    },
    Case {
        lang: "csharp-spec-namespace-other-file",
        files: &[
            (
                "Alpha/Widget.cs",
                "namespace Alpha\n{\n    public class Widget { public void M() {} }\n}\n",
            ),
            (
                "Beta/Widget.cs",
                "namespace Beta\n{\n    public class Widget { public void M() {} }\n}\n",
            ),
            ("Gadget.cs", "public class Gadget { public void M() {} }\n"),
            (
                "Alpha/Gadget.cs",
                "namespace Alpha\n{\n    public class Gadget { public void M() {} }\n}\n",
            ),
            (
                "Alpha/User.cs",
                r#"namespace Alpha
{
    public class User
    {
        Widget _f = new Widget();
        public void Go(Widget p)
        {
            new Widget().M(); // new
            p.M(); // param
            _f.M(); // field
        }
        void Use(Gadget g) { g.M(); } // inner
    }
}
"#,
            ),
        ],
        checks: &[
            Has("Alpha.Widget.M", "// new", "exact"),
            Not("Beta.Widget.M", "// new", ""),
            Has("Alpha.Widget.M", "// param", "exact"),
            Not("Beta.Widget.M", "// param", ""),
            Has("Alpha.Widget.M", "// field", "exact"),
            Has("Alpha.Gadget.M", "// inner", "exact"),
            Not("Gadget.cs Gadget.M", "// inner", ""),
        ],
    },
    Case {
        lang: "csharp-spec-nested-reaches-outer",
        files: &[(
            "P.cs",
            r#"class Base { public void Inherited() {} }
class Holder
{
    public static void Const() {}
    public static void Inherited() {}
    public class In : Base
    {
        public void Go()
        {
            Const(); // outer
            Inherited(); // base
        }
    }
}
"#,
        )],
        checks: &[
            Has("Holder.Const", "// outer", "exact"),
            Has("Base.Inherited", "// base", ""),
            Not("Holder.Inherited", "// base", ""),
        ],
    },
    Case {
        lang: "csharp-spec-ref-out-args",
        files: &[(
            "P.cs",
            r#"class K
{
    public void R(int x) {}
    public void R(ref int x) {}
    public void O(out int x) { x = 0; }
    public void O(int x, int y) {}
    public void I(in int x) {}
    public void I(string x) {}
    public void Go()
    {
        int n = 0;
        R(n); // plain
        R(ref n); // byref
        O(out n); // outarg
        I(n); // inplain
        I(in n); // inarg
    }
}
"#,
        )],
        checks: &[
            Has("K.R(int)", "// plain", "exact"),
            Not("K.R(ref int)", "// plain", ""),
            Has("K.R(ref int)", "// byref", "exact"),
            Not("K.R(int)", "// byref", ""),
            Has("K.O(out int)", "// outarg", "exact"),
            Not("K.O(int, int)", "// outarg", ""),
            Has("K.I(in int)", "// inplain", "exact"),
            Has("K.I(in int)", "// inarg", "exact"),
            Not("K.I(string)", "// inplain", ""),
        ],
    },
    Case {
        lang: "csharp-spec-type-arg-count",
        files: &[(
            "P.cs",
            r#"class D {}
class K
{
    public void G() {}
    public void G<T>() {}
    public void G<T, U>() {}
    public void H<T>(T x) {}
    public void H(int x) {}
    public void B<T>(T x) where T : D {}
    public void B(int x) {}
    public void Go()
    {
        G(); // none
        G<int>(); // one
        G<int, string>(); // two
        H("s"); // inferred
        B(new D()); // bounded
    }
}
"#,
        )],
        checks: &[
            Has("K.G()", "// none", "exact"),
            Not("K.G<T>()", "// none", ""),
            Not("K.G<T, U>()", "// none", ""),
            Has("K.G<T>()", "// one", "exact"),
            Not("K.G()", "// one", ""),
            Not("K.G<T, U>()", "// one", ""),
            Has("K.G<T, U>()", "// two", "exact"),
            Not("K.G<T>()", "// two", ""),
            Has("K.H<T>(T)", "// inferred", "exact"),
            Not("K.B(int)", "// bounded", ""),
        ],
    },
    Case {
        lang: "csharp-spec-array-argument",
        files: &[(
            "P.cs",
            r#"class K
{
    public static void Arr(int[] a) {}
    public static void Arr(string s) {}
    public static void Grid(int[,] a) {}
    public static void Grid(int[] a) {}
    public void Go()
    {
        K.Arr(new int[1]); // sized
        K.Arr(new int[] { 1, 2 }); // filled
        K.Grid(new int[2, 3]); // grid
    }
}
"#,
        )],
        checks: &[
            Has("K.Arr(int[])", "// sized", "exact"),
            Not("K.Arr(string)", "// sized", ""),
            Has("K.Arr(int[])", "// filled", "exact"),
            Not("K.Arr(string)", "// filled", ""),
            Not("K.Grid(int[])", "// grid", ""),
        ],
    },
    Case {
        lang: "csharp-spec-nameof-operand",
        files: &[(
            "P.cs",
            r#"class C1 { public static void M() {} }
class K
{
    public string Name() { return nameof(C1.M); } // operand
    public void Use(System.Action a) {}
    public void Go() { Use(C1.M); } // group
}
"#,
        )],
        checks: &[
            Has("C1.M", "// operand", "unresolved"),
            Not("C1.M", "// operand", "exact"),
            Has("C1.M", "// group", ""),
        ],
    },
    Case {
        lang: "csharp-spec-explicit-beside-public",
        files: &[(
            "P.cs",
            r#"interface IEx { void X(); void X(string s); }
interface ISub : IEx {}
interface IOther { void X(); }
class Ex : ISub, IOther
{
    void IEx.X() {}
    public void X() {}
    public void X(string s) {}
}
class OnlyEx : IEx { void IEx.X() {} void IEx.X(string s) {} }
interface IGen<T> { void G(); }
class Gen : IGen<int>, IGen<string> { void IGen<int>.G() {} public void G() {} }
class Panel
{
    void Run(IEx ie, ISub sub, IOther o, Ex ex, IGen<string> g)
    {
        ie.X(); // via-iface
        sub.X(); // via-sub
        ie.X("a"); // public-overload
        o.X(); // via-other
        ex.X(); // on-class
        g.G(); // generic
    }
}
"#,
        )],
        checks: &[
            Has("IEx.X", "// via-iface", "exact"),
            Not("Ex.X", "// via-iface", ""),
            Not("Ex.X", "// via-sub", ""),
            Has("Ex.X", "// public-overload", "hierarchy"),
            Has("Ex.X", "// via-other", "hierarchy"),
            Has("Ex.X", "// on-class", "exact"),
            Has("OnlyEx.X", "// via-iface", "hierarchy"),
            Has("Gen.G", "// generic", "hierarchy"),
        ],
    },
    Case {
        lang: "csharp-spec-reimplementation",
        files: &[(
            "P.cs",
            r#"interface IR { void R(); }
class RB : IR { public void R() {} }
class RD : RB, IR { public new void R() {} }
class RD2 : RB { public new void R() {} }
class RE : RB, IR { void IR.R() {} }
class RO : RB, IR { public new int R() { return 1; } }
class RS : RD {}
class Panel
{
    void Swap(ref IR r) { r = new RB(); }
    void Look(IR r) {}
    void Run(IR p)
    {
        IR a = new RD(); Look(a);
        a.R(); // relisted
        IR b = new RD2();
        b.R(); // not-relisted
        IR c = new RE();
        c.R(); // explicit
        IR d = new RO();
        d.R(); // other-result
        IR e = new RS();
        System.Action f = () => e.R(); // below
        IR g = new RD(); g = p;
        g.R(); // assigned
        IR h = new RD(); Swap(ref h);
        h.R(); // by-ref
        p.R(); // param
    }
}
"#,
        )],
        checks: &[
            Has("IR.R", "// relisted", "exact"),
            Has("RD.R", "// relisted", "hierarchy"),
            Not("RB.R", "// relisted", ""),
            Has("RB.R", "// not-relisted", "hierarchy"),
            Not("RB.R", "// explicit", ""),
            Has("RB.R", "// other-result", "hierarchy"),
            Not("RB.R", "// below", ""),
            Has("RD.R", "// below", "hierarchy"),
            Has("RB.R", "// assigned", "hierarchy"),
            Has("RB.R", "// by-ref", "hierarchy"),
            Has("RB.R", "// param", "hierarchy"),
        ],
    },
    // The same where the new member is no implementation of the interface's, or the class made is
    // not the one its name suggests.
    Case {
        lang: "csharp-spec-reimplementation-doubt",
        files: &[
            (
                "A.cs",
                r#"struct Big { public int A; }
interface IS { void S(in Big a); int T(); }
class SB : IS { public void S(in Big a) {} public int T() { return 1; } }
class SD : SB, IS
{
    int[] f = new int[1];
    public void S(Big a) {}
    public new ref int T() { return ref f[0]; }
}
class RB : IS { public void S(in Big a) {} public int T() { return 1; } }
class RD : RB, IS { public new void S(in Big a) {} public new int T() { return 2; } }
class RQ : RB {}
"#,
            ),
            (
                "B.cs",
                r#"using RD = RQ;
class B
{
    void Run(Big v, IS p)
    {
        IS s = new SD();
        s.S(v); // by-value
        s.T(); // ref-result
        IS a = new RD();
        a.T(); // alias
    }
}
"#,
            ),
            (
                "N1.cs",
                "using N1;\ninterface IN { void N(Foo f); }\nclass NB : IN { public void N(Foo f) {} }\n",
            ),
            (
                "N2.cs",
                "using N2;\nclass ND : NB, IN { public void N(Foo f) {} }\n",
            ),
            (
                "Foo.cs",
                "namespace N1 { class Foo {} }\nnamespace N2 { class Foo {} }\n",
            ),
            (
                "N3.cs",
                "class N { void Run(N1.Foo f) { IN n = new ND();\nn.N(f); // other-namespace\n} }\n",
            ),
            (
                "C.cs",
                r#"class C<T> where T : RB, new()
{
    void Run(IS p)
    {
        IS a = new T();
        a.T(); // type-parameter
        IS x = new RD(); @x = p;
        x.T(); // verbatim
        IS y = new RD();
        y.T(); // plain
    }
}
"#,
            ),
        ],
        checks: &[
            Has("NB.N", "// other-namespace", "hierarchy"),
            Has("SB.S", "// by-value", "hierarchy"),
            Has("SB.T", "// ref-result", "hierarchy"),
            Has("RB.T", "// alias", "hierarchy"),
            Has("RB.T", "// type-parameter", "hierarchy"),
            Has("RB.T", "// verbatim", "hierarchy"),
            Not("RB.T", "// plain", ""),
        ],
    },
    Case {
        lang: "csharp-spec-method-group-target",
        files: &[(
            "P.cs",
            r#"using System;
class C1 {}
class C2 {}
delegate C1 Maker(int x);
class Host
{
    public C1 Make(int x) { return null; }
    public C2 Make(string x) { return null; }
}
class K
{
    public void Use(Func<int, C1> f) {}
    public void Go()
    {
        var h = new Host();
        Func<int, C1> a = h.Make; // func
        Maker b = h.Make; // named
        var c = new Maker(h.Make); // created
        Func<string, C2> d = h.Make; // other
        Use(h.Make); // passed
    }
}
"#,
        )],
        checks: &[
            Has("Host.Make(int)", "// func", "exact"),
            Not("Host.Make(string)", "// func", ""),
            Has("Host.Make(int)", "// named", "exact"),
            Not("Host.Make(string)", "// named", ""),
            Has("Host.Make(int)", "// created", "exact"),
            Not("Host.Make(string)", "// created", ""),
            Has("Host.Make(string)", "// other", "exact"),
            Not("Host.Make(int)", "// other", ""),
            Has("Host.Make(int)", "// passed", "probable"),
            Has("Host.Make(string)", "// passed", "probable"),
            Has("Host.Make", "// passed", "exact"),
        ],
    },
    Case {
        lang: "csharp-spec-delegate-invocation",
        files: &[(
            "P.cs",
            r#"using System;
class C1 { public void M() {} }
class C2 { public void M() {} }
class K
{
    static C2 MakeC2() { return null; }
    public void Go(Func<C2> p)
    {
        Func<int, C1> f = n => null;
        Func<C2> g = MakeC2;
        f(1).M(); // one
        g().M(); // two
        p().M(); // param
    }
}
"#,
        )],
        checks: &[
            Has("C1.M", "// one", "exact"),
            Not("C2.M", "// one", ""),
            Has("C2.M", "// two", "exact"),
            Not("C1.M", "// two", ""),
            Has("C2.M", "// param", "exact"),
            Not("C1.M", "// param", ""),
        ],
    },
    Case {
        lang: "csharp-spec-lambda-target-params",
        files: &[(
            "P.cs",
            r#"using System;
class A { public int Cnt() { return 1; } }
class B { public int Cnt() { return 2; } }
delegate int Pick(B b);
class K
{
    public Func<A, int> Made() { return x => x.Cnt(); } // returned
    public void Go()
    {
        Func<A, int> f = x => x.Cnt(); // func
        Func<A, B, int> g = (x, y) => y.Cnt(); // second
        Pick p = b => b.Cnt(); // named
        Action<A> h = (A z) => z.Cnt(); // typed
    }
}
"#,
        )],
        checks: &[
            Has("A.Cnt", "// func", "exact"),
            Not("B.Cnt", "// func", ""),
            Has("B.Cnt", "// second", "exact"),
            Not("A.Cnt", "// second", ""),
            Has("B.Cnt", "// named", "exact"),
            Has("A.Cnt", "// returned", "exact"),
            Has("A.Cnt", "// typed", "exact"),
        ],
    },
    Case {
        lang: "csharp-spec-lambda-overload",
        files: &[(
            "P.cs",
            r#"using System;
class K
{
    public static void Act(Action a) {}
    public static void Act(Func<int> f) {}
    public static void One(Action<int> a) {}
    public static void One(Action a) {}
    static int F() { return 1; }
    public void Go()
    {
        K.Act(() => 1); // value
        K.Act(() => { }); // block
        K.Act(() => { return 2; }); // returns
        K.Act(() => F()); // call
        K.One(x => { }); // onearg
        K.One(() => { }); // noarg
    }
}
"#,
        )],
        checks: &[
            Has("K.Act(Func<int>)", "// value", "exact"),
            Not("K.Act(Action)", "// value", ""),
            Has("K.Act(Action)", "// block", "exact"),
            Not("K.Act(Func<int>)", "// block", ""),
            Has("K.Act(Func<int>)", "// returns", "exact"),
            Not("K.Act(Action)", "// returns", ""),
            Has("K.Act(Action)", "// call", "probable"),
            Has("K.Act(Func<int>)", "// call", "probable"),
            Has("K.One(Action<int>)", "// onearg", "exact"),
            Not("K.One(Action)", "// onearg", ""),
            Has("K.One(Action)", "// noarg", "exact"),
            Not("K.One(Action<int>)", "// noarg", ""),
        ],
    },
    Case {
        lang: "csharp-spec-indexer-overload",
        files: &[(
            "P.cs",
            r#"using System;
class C1 { public void M() {} }
class C2 { public void M() {} }
class Props
{
    public C2 this[int i] { get { return null; } }
    public C1 this[string s] { get { return null; } }
    public C1 this[int r, int c] { get { return null; } }
}
class Bag
{
    public C1 this[int i] { get { return null; } }
    public C1 this[string s] { get { return null; } }
}
class K
{
    Props fp = new Props();
    int Get() { return 1; }
    public void Go(Props pq, Bag bag, string key, int n)
    {
        var pp = new Props();
        pp[1].M(); // int
        pp["k"].M(); // str
        pp[key].M(); // strvar
        pq[n].M(); // intvar
        fp["k"].M(); // field
        pp[1, 2].M(); // two
        var u = pp["k"];
        u.M(); // viavar
        pp[Get()].M(); // call
        bag[Get()].M(); // same
    }
}
"#,
        )],
        checks: &[
            Has("C2.M", "// int", "exact"),
            Not("C1.M", "// int", ""),
            Has("C1.M", "// str", "exact"),
            Not("C2.M", "// str", ""),
            Has("C1.M", "// strvar", "exact"),
            Not("C2.M", "// strvar", ""),
            Has("C2.M", "// intvar", "exact"),
            Has("C1.M", "// field", "exact"),
            Not("C2.M", "// field", ""),
            Has("C1.M", "// two", "exact"),
            Not("C2.M", "// two", ""),
            Has("C1.M", "// viavar", "exact"),
            Not("C2.M", "// viavar", ""),
            Has("C2.M", "// call", "exact"),
            Has("C1.M", "// same", "exact"),
        ],
    },
    Case {
        lang: "csharp-spec-array-creation-element",
        files: &[(
            "P.cs",
            r#"class C1 { public void M() {} }
class C2 { public void M() {} }
class K
{
    public void Go(C1 a)
    {
        var mat = new C1[1, 1];
        mat[0, 0].M(); // multi
        var row = new C2[3];
        row[0].M(); // sized
        var imp = new[] { new C2(), new C2() };
        imp[0].M(); // implicit
        foreach (var e in imp) e.M(); // each
        var mix = new[] { new C1(), a };
        mix[0].M(); // mixed
    }
}
"#,
        )],
        checks: &[
            Has("C1.M", "// multi", "exact"),
            Not("C2.M", "// multi", ""),
            Has("C2.M", "// sized", "exact"),
            Has("C2.M", "// implicit", "exact"),
            Not("C1.M", "// implicit", ""),
            Has("C2.M", "// each", "exact"),
            Not("C2.M", "// mixed", ""),
        ],
    },
    Case {
        lang: "csharp-spec-null-conditional-element",
        files: &[(
            "P.cs",
            r#"using System.Collections.Generic;
class C1 { public void M() {} public C2 Child = new C2(); }
class C2 { public void M() {} }
class Props
{
    public C2 this[int i] { get { return null; } }
    public C1 this[string s] { get { return null; } }
}
class K
{
    public void Go(List<C1> arr, Dictionary<string, C2> map, Props pp)
    {
        arr?[0].M(); // list
        map?["k"].M(); // dict
        arr?[0].Child.M(); // field
        pp?["k"].M(); // indexer
        var first = arr?[0];
        first.M(); // viavar
    }
}
"#,
        )],
        checks: &[
            Has("C1.M", "// list", "exact"),
            Not("C2.M", "// list", ""),
            Has("C2.M", "// dict", "exact"),
            Has("C2.M", "// field", "exact"),
            Not("C1.M", "// field", ""),
            Has("C1.M", "// indexer", "exact"),
            Not("C2.M", "// indexer", ""),
            Has("C1.M", "// viavar", "exact"),
            Has("Props.this", "// indexer", "exact"),
        ],
    },
    Case {
        lang: "csharp-spec-conditional-coalesce-type",
        files: &[(
            "P.cs",
            r#"using System;
class C1 { public void M() {} }
class C2 { public void M() {} }
class A { public virtual void N() {} }
class B : A { public override void N() {} }
class K
{
    C2 x;
    public void Go(A a, B b, C1 maybe, bool c)
    {
        (maybe ?? new C1()).M(); // coalesce
        (c ? new C1() : new C1()).M(); // same
        (c ? b : a).N(); // base
        (c ? a : b).N(); // flip
        var y = c ? b : a;
        y.N(); // condvar
        var x = maybe ?? new C1();
        x.M(); // shadow
        (maybe ?? throw new Exception()).M(); // throws
        (c ? null : maybe).M(); // nullside
        (maybe ?? Lib.Fetch()).M(); // oneside
        (c ? new C1() : new C2()).M(); // unrelated
        var sc = c ? Lib.Name : null;
        Take(sc); // value
    }
    void Take(string s) {}
}
"#,
        )],
        checks: &[
            Has("C1.M", "// coalesce", "exact"),
            Not("C2.M", "// coalesce", ""),
            Has("C1.M", "// same", "exact"),
            Has("A.N", "// base", "exact"),
            Has("B.N", "// base", "hierarchy"),
            Has("A.N", "// flip", "exact"),
            Has("A.N", "// condvar", "exact"),
            Has("B.N", "// condvar", "hierarchy"),
            Has("C1.M", "// shadow", "exact"),
            Not("C2.M", "// shadow", ""),
            Has("C1.M", "// throws", "exact"),
            Has("C1.M", "// nullside", "exact"),
            Has("C1.M", "// oneside", "probable"),
            Not("C1.M", "// unrelated", ""),
            Not("C2.M", "// unrelated", ""),
            Has("K.Take", "// value", "exact"),
        ],
    },
    Case {
        lang: "csharp-spec-inherited-member-lookup",
        files: &[(
            "P.cs",
            r#"class Basis
{
    public void Hm() {}
    public void Om() {}
    public virtual void Vm() {}
    public static void SBase() {}
    public void Over(int x) {}
    public virtual void Wm(Basis b) {}
    public void Put(int n) {}
}
class Derived : Basis
{
    public new void Hm() {}
    public override void Vm() {}
    public void Over(object x) {}
    public override void Wm(Basis b) {}
    public void Put(string s) {}
    public void Run()
    {
        Hm(); // bare-hides
        base.Hm(); // base-hides
        Om(); // bare-inherits
        this.Om(); // this-inherits
        this.Hm(); // this-hides
        base.Vm(); // base-virt
        Vm(); // bare-overrides
    }
}
class Leaf : Derived { }
class Item { }
class Video : Item { public void SetVersion(int n) {} }
class Finder { public Item Find(int id) { return null; } }
class App
{
    static Basis Make() { return null; }
    static void Main(Finder finder)
    {
        var d = new Derived();
        d.Om(); // recv-inherits
        d.Hm(); // recv-hides
        Basis b = d;
        b.Hm(); // upcast-hides
        b.Vm(); // upcast-virt
        Derived.SBase(); // static-inherits
        d.Over(1); // derived-takes
        new Leaf().Om(); // two-up
        new Leaf().Hm(); // one-up
        d.Wm(Make()); // same-params
        d.Put(Lib.Get()); // open-arg
        d.Put(1); // int-arg
        var item = finder.Find(1);
        item.SetVersion(2); // no-base-method
    }
}
"#,
        )],
        checks: &[
            Has(
                "Basis.Om",
                "// recv-inherits",
                "exact: inherited by Derived",
            ),
            Has("Basis.Om", "// two-up", "exact"),
            Has("Basis.Om", "// this-inherits", "exact"),
            Not("Basis.Hm", "// bare-hides", ""),
            Not("Basis.Hm", "// this-hides", ""),
            Not("Basis.Hm", "// recv-hides", ""),
            Not("Basis.Hm", "// one-up", ""),
            Has("Basis.Hm", "// base-hides", "exact"),
            Has("Basis.Hm", "// upcast-hides", "exact"),
            Has("Derived.Hm", "// bare-hides", "exact"),
            Has("Derived.Hm", "// one-up", "exact"),
            Not("Derived.Hm", "// upcast-hides", ""),
            Not("Basis.Vm", "// bare-overrides", ""),
            Has("Basis.Vm", "// base-virt", "exact"),
            Has("Derived.Vm", "// upcast-virt", "hierarchy"),
            Has("Basis.SBase", "// static-inherits", "exact"),
            Not("Basis.Over(int)", "// derived-takes", ""),
            Has("Derived.Over(object)", "// derived-takes", "exact"),
            Not("Basis.Wm", "// same-params", ""),
            Has("Derived.Wm", "// same-params", "exact"),
            Has("Basis.Put", "// open-arg", "hierarchy"),
            Has("Basis.Put", "// int-arg", "exact"),
            Has("Video.SetVersion", "// no-base-method", "hierarchy"),
        ],
    },
    Case {
        lang: "csharp-spec-interface-mapping",
        files: &[(
            "P.cs",
            r#"interface IMap { void Mapped(); }
interface IOwn { void Mapped(); }
class MapBase { public void Mapped() {} }
class MapDer : MapBase, IMap { }
class MapOwn : MapBase, IMap { public new void Mapped() {} }
class OwnDer : MapBase, IOwn { public new void Mapped() {} }
class Panel
{
    void Run(IMap im, IOwn io, MapDer md, MapBase mb)
    {
        im.Mapped(); // via-iface
        io.Mapped(); // via-own
        md.Mapped(); // on-der
        mb.Mapped(); // on-base
    }
}
"#,
        )],
        checks: &[
            Has("MapBase.Mapped", "// via-iface", "hierarchy"),
            Has("MapOwn.Mapped", "// via-iface", "hierarchy"),
            Has("IMap.Mapped", "// via-iface", "exact"),
            Not("MapBase.Mapped", "// via-own", ""),
            Has("MapBase.Mapped", "// on-der", "exact"),
            Has("MapBase.Mapped", "// on-base", "exact"),
            Not("IMap.Mapped", "// on-base", ""),
        ],
    },
    Case {
        lang: "csharp-spec-object-virtual",
        files: &[(
            "P.cs",
            r#"class A
{
    public override string ToString() { return "A"; }
    public override int GetHashCode() { return 1; }
    public override bool Equals(object o) { return false; }
}
class Plain { public new string ToString() { return "P"; } }
class Panel
{
    void Run(object o, A a, System.Object so)
    {
        o.ToString(); // obj-tostring
        o.GetHashCode(); // obj-hash
        o.Equals(a); // obj-equals
        so.ToString(); // sysobj
        a.ToString(); // on-a
    }
}
"#,
        )],
        checks: &[
            Has("A.ToString", "// obj-tostring", "hierarchy"),
            Not("A.ToString", "// obj-tostring", "exact"),
            Has("A.GetHashCode", "// obj-hash", "hierarchy"),
            Has("A.Equals", "// obj-equals", "hierarchy"),
            Has("A.ToString", "// sysobj", "hierarchy"),
            Not("Plain.ToString", "// obj-tostring", ""),
            Has("A.ToString", "// on-a", "exact"),
            Not("A.GetHashCode", "// obj-tostring", ""),
        ],
    },
    Case {
        lang: "csharp-spec-variance",
        files: &[(
            "P.cs",
            r#"class A { public void N() {} }
class B : A { }
class C1 { }
interface IProd<out T> { T Get(); }
interface ISink<in T> { void Put(T t); }
interface IBox<T> { T Get(); }
class Prod<T> : IProd<T> { public T Get() { return default; } }
class Sink<T> : ISink<T> { public void Put(T t) {} }
class Box<T> : IBox<T> { public T Get() { return default; } }
static class Pick
{
    public static void One(IProd<A> x) {}
    public static void One(IProd<object> x) {}
    public static void Two(ISink<A> x) {}
    public static void Two(ISink<B> x) {}
    public static void Three(IBox<A> x) {}
    public static void Three(IBox<object> x) {}
    public static void Four(IProd<A> x) {}
    public static void Four(IProd<C1> x) {}
    public static void Five(IProd<int> x) {}
    public static void Five(IProd<object> x) {}
}
class Panel
{
    void Run()
    {
        Pick.One(new Prod<B>()); // out-better
        Pick.Two(new Sink<object>()); // in-better
        Pick.Three(new Box<A>()); // invariant
        Pick.Four(new Prod<C1>()); // unrelated-arg
        Pick.Five(new Prod<int>()); // value-arg
        IProd<A> pa = new Prod<B>();
        pa.Get().N(); // variance-1
    }
}
"#,
        )],
        checks: &[
            Has("Pick.One(IProd<A>)", "// out-better", "exact"),
            Not("Pick.One(IProd<object>)", "// out-better", ""),
            Has("Pick.Two(ISink<A>)", "// in-better", "exact"),
            Not("Pick.Two(ISink<B>)", "// in-better", ""),
            Has("Pick.Three(IBox<A>)", "// invariant", "exact"),
            Not("Pick.Three(IBox<object>)", "// invariant", ""),
            Has("Pick.Four(IProd<C1>)", "// unrelated-arg", "exact"),
            Not("Pick.Four(IProd<A>)", "// unrelated-arg", ""),
            Has("Pick.Five(IProd<int>)", "// value-arg", "exact"),
            Not("Pick.Five(IProd<object>)", "// value-arg", ""),
            Has("A.N", "// variance-1", "exact"),
        ],
    },
    Case {
        lang: "csharp-spec-override-receiver",
        files: &[(
            "P.cs",
            r#"abstract class Shape
{
    public abstract void Draw();
    public virtual void Name() {}
    public void Render() { Draw(); } // render
}
class Circle : Shape
{
    public override void Draw() {}
    public override void Name() {}
}
class Square : Shape { public override void Draw() {} }
sealed class Leaf : Circle { public override void Name() {} }
class Mid : Circle { public sealed override void Draw() {} }
interface IBase { void BaseM(); }
interface IDer : IBase { void DerM(); }
class Impl : IDer { public void BaseM() {} public void DerM() {} }
class App
{
    static void Main(IDer d, Impl impl, Leaf lf)
    {
        Shape s = new Circle();
        s.Name(); // via-shape
        new Circle().Name(); // on-circle
        new Square().Name(); // on-square
        lf.Name(); // on-leaf
        new Mid().Draw(); // on-mid
        d.BaseM(); // via-ider
        impl.BaseM(); // on-impl
    }
}
"#,
        )],
        checks: &[
            Has("Shape.Name", "// via-shape", "exact"),
            Has("Circle.Name", "// via-shape", "hierarchy"),
            Not("Shape.Name", "// on-circle", ""),
            Has("Leaf.Name", "// on-circle", "hierarchy"),
            Has("Shape.Name", "// on-square", "exact"),
            Not("Shape.Name", "// on-leaf", ""),
            Not("Circle.Name", "// on-leaf", ""),
            Has("Leaf.Name", "// on-leaf", "exact"),
            Not("Shape.Draw", "// on-mid", ""),
            Not("Circle.Draw", "// on-mid", ""),
            Has("Mid.Draw", "// on-mid", "exact"),
            Has("Circle.Draw", "// render", "hierarchy"),
            Has("Mid.Draw", "// render", "hierarchy"),
            Has("IBase.BaseM", "// via-ider", "exact"),
            Has("Impl.BaseM", "// via-ider", "hierarchy"),
            Has("IBase.BaseM", "// on-impl", "hierarchy"),
        ],
    },
    Case {
        lang: "csharp-spec-generic-call-result",
        files: &[(
            "P.cs",
            r#"using System;
using System.Collections.Generic;
class Animal { public void Walk() {} public void Hop() {} }
class Bird : Animal { public void Fly() {} public new void Hop() {} }
class Cart { public void Roll() {} }
class Wheel { public void Spin() {} }
class K { public void N() {} }
interface IProd<out T> { T Get(); }
class Crate<T>
{
    public T Item;
    public T Get() { return Item; }
    public Crate<R> Map<R>(R r) { return null; }
}
class Duo<TLeft, TRight>
{
    public TLeft First;
    public TRight Second;
    public Duo<TRight, TLeft> Swap() { return null; }
}
class Crtp<T> where T : Crtp<T>
{
    public T Self() { return (T)this; }
    public void Own() {}
}
class Concrete : Crtp<Concrete> { public void Extra() {} }
interface IMake<T> { }
class Maker : IMake<Maker> { public void Ping() {} }
static class Inf
{
    public static T Id<T>(T t) { return t; }
    public static T Pick<T>(T a, T b) { return a; }
    public static T Keep<T>(T t) where T : Animal { return t; }
    public static T First<T>(List<T> xs) { return xs[0]; }
    public static T Sum<T>(T[] xs) { return xs[0]; }
    public static S Tap<S>(S s, Action<S> act) { return s; }
    public static List<T> Many<T>(T t) { return null; }
}
static class App
{
    static T Build<T>() where T : IMake<T> { return default; }
    static Animal Zoo() { return null; }
    static void Main(IProd<K> pk, bool flag)
    {
        var a = new Animal(); var b = new Bird(); var k = new K();
        Inf.Id(a).Walk(); // id-local
        Inf.Id(new Cart()).Roll(); // id-new
        Inf.Id(k).N(); // id-letter
        pk.Get().N(); // iface-letter
        Inf.Pick(b, a).Walk(); // pick-common
        Inf.Pick(b, b).Fly(); // pick-same
        Inf.Pick(Zoo(), b).Hop(); // open-arg
        (flag ? Inf.Id(b) : Inf.Id(a)).Hop(); // either
        Inf.Keep(b).Fly(); // keep-bound
        var carts = new List<Cart>();
        Inf.First(carts).Roll(); // first-list
        Inf.Sum(new Wheel[2]).Spin(); // sum-array
        Inf.Tap(new Cart(), c => { }).Roll(); // tap-result
        var w = Inf.Id(new Wheel());
        w.Spin(); // local-id
        foreach (var m in Inf.Many(a)) m.Walk(); // many-element
        var c1 = new Crate<Cart>();
        c1.Map(new Wheel()).Get().Spin(); // map-get
        var nested = new Crate<Crate<Cart>>();
        nested.Get().Get().Roll(); // nested-get
        var duo = new Duo<Cart, Wheel>();
        duo.Swap().First.Spin(); // swap-first
        duo.Swap().Second.Roll(); // swap-second
        var sw = duo.Swap();
        sw.First.Spin(); // local-swap
        new Concrete().Self().Extra(); // crtp-extra
        new Concrete().Self().Own(); // crtp-own
        Build<Maker>().Ping(); // build-written
        var mk = Build<Maker>();
        mk.Ping(); // local-build
    }
}
"#,
        )],
        checks: &[
            Has("Animal.Walk", "// id-local", "exact"),
            Has("Cart.Roll", "// id-new", "exact"),
            Has("K.N", "// id-letter", "exact"),
            Has("K.N", "// iface-letter", "exact"),
            Has("Animal.Walk", "// pick-common", "exact"),
            Has("Bird.Fly", "// pick-same", "exact"),
            Not("Bird.Hop", "// open-arg", ""),
            Not("Bird.Hop", "// either", ""),
            Has("Bird.Fly", "// keep-bound", "exact"),
            Has("Cart.Roll", "// first-list", "exact"),
            Has("Wheel.Spin", "// sum-array", "exact"),
            Has("Cart.Roll", "// tap-result", "exact"),
            Has("Wheel.Spin", "// local-id", "exact"),
            Has("Animal.Walk", "// many-element", "exact"),
            Has("Wheel.Spin", "// map-get", "exact"),
            Has("Cart.Roll", "// nested-get", "exact"),
            Has("Wheel.Spin", "// swap-first", "exact"),
            Has("Cart.Roll", "// swap-second", "exact"),
            Has("Wheel.Spin", "// local-swap", "exact"),
            Has("Concrete.Extra", "// crtp-extra", "exact"),
            Has("Crtp.Own", "// crtp-own", "exact"),
            Has("Maker.Ping", "// build-written", "exact"),
            Has("Maker.Ping", "// local-build", "exact"),
        ],
    },
    Case {
        lang: "csharp-spec-generic-result-across-files",
        files: &[
            (
                "Lib.cs",
                r#"namespace Lib
{
    public class Shelf<T>
    {
        public T Item;
        public T Get() { return Item; }
        public Shelf<R> Map<R>(R r) { return null; }
    }
    public static class Tools
    {
        public static T Id<T>(T t) { return t; }
        public static Shelf<T> Wrap<T>() { return null; }
        public static T Load<T>(string key) where T : Part { return null; }
    }
    public class Part { public void Check() {} }
    public class Cart : Part { public void Roll() {} }
    public class Wheel : Part { public void Spin() {} }
}
"#,
            ),
            (
                "P.cs",
                r#"using Lib;
class App
{
    Shelf<Cart> shelf;
    void Run(Cart cart)
    {
        Tools.Id(cart).Roll(); // id-param
        shelf.Map(new Wheel()).Get().Spin(); // field-map-get
        Tools.Wrap<Cart>().Item.Roll(); // wrap-item
        Tools.Wrap<Wheel>().Get().Spin(); // wrap-get
        Tools.Load<Wheel>("w").Spin(); // load-written
        Tools.Load<Cart>("c").Check(); // load-inherited
        var part = Tools.Load<Cart>("c");
        part.Roll(); // local-load
    }
}
"#,
            ),
        ],
        checks: &[
            Has("Cart.Roll", "// id-param", "exact"),
            Has("Wheel.Spin", "// field-map-get", "exact"),
            Has("Cart.Roll", "// wrap-item", "exact"),
            Has("Wheel.Spin", "// wrap-get", "exact"),
            Has("Wheel.Spin", "// load-written", "exact"),
            Has("Part.Check", "// load-inherited", "exact"),
            Has("Cart.Roll", "// local-load", "exact"),
        ],
    },
    Case {
        lang: "csharp-spec-tuples-deconstruction",
        files: &[(
            "P.cs",
            r#"using System;
using System.Collections.Generic;
using System.Threading.Tasks;
class Cart { public void Roll() {} public void Tag() {} }
class Wheel { public void Spin() {} public void Tag() {} }
class Axle
{
    public Cart Left = new Cart();
    public Wheel Right = new Wheel();
    public void Deconstruct(out Cart left, out Wheel right) { left = Left; right = Right; }
}
record Person(Cart First, Wheel Second);
record Emp(Wheel Spare, Cart Boss, Cart Extra) : Person(Boss, Spare);
class Depot
{
    public (Cart Front, Wheel Back) Pair() { return (new Cart(), new Wheel()); }
    public Task<(Cart Front, Wheel Back)> PairAsync() { return Task.FromResult(Pair()); }
    public (Wheel, Cart) Mixed(int n) { return (new Wheel(), new Cart()); }
    public (Cart, Wheel) Mixed(string s) { return (new Cart(), new Wheel()); }
}
class Shop
{
    (Cart Front, Wheel Back) stock;
    (Wheel, Cart) Bare() { return (new Wheel(), new Cart()); }
    async Task Run(Axle axle, Person p, Emp emp, Depot depot, (Cart Front, Wheel Back) tp, List<(Cart Front, Wheel Back)> all, object o, string key)
    {
        var t = (First: new Cart(), Second: new Wheel());
        t.First.Roll(); // lit-named
        t.Second.Tag(); // lit-second
        t.Item2.Spin(); // lit-item
        var (dx, dy) = axle;
        dx.Roll(); // decon-first
        dy.Tag(); // decon-second
        var (f, s) = p;
        f.Roll(); // record-first
        s.Tag(); // record-second
        var (e1, e2) = emp;
        e1.Tag(); // record-base
        var (b1, b2, b3) = emp;
        b1.Tag(); // record-three
        var (tx, ty) = (new Wheel(), new Cart());
        tx.Tag(); // literal-first
        ty.Roll(); // literal-second
        var (m1, m2) = (axle, new Wheel());
        m1.Left.Roll(); // literal-name
        var (c1, w1) = tp;
        w1.Tag(); // tuple-param
        var (c2, w2) = depot.Pair();
        c2.Tag(); // tuple-call
        var (w3, c3) = Bare();
        w3.Tag(); // tuple-own
        var (c4, w4) = await depot.PairAsync().ConfigureAwait(false);
        w4.Tag(); // tuple-await
        var (c5, _) = all[0];
        c5.Roll(); // tuple-element
        var (x1, x2) = depot.Mixed(key);
        x1.Tag(); // overloads
        tp.Front.Roll(); // elem-param
        tp.Item2.Spin(); // elem-item
        stock.Back.Tag(); // elem-field
        depot.Pair().Back.Spin(); // elem-call
        Bare().Item2.Tag(); // elem-own
        var n = depot.Pair();
        n.Front.Tag(); // elem-local
        var back = tp.Back;
        back.Tag(); // elem-var
        if (axle is var av) av.Left.Roll(); // var-pattern
        if (axle is { Right: var rw }) rw.Tag(); // prop-var
        if (o is Axle { Left: var lf }) lf.Tag(); // typed-prop-var
    }
}
"#,
        )],
        checks: &[
            Has("Cart.Roll", "// lit-named", "exact"),
            Has("Wheel.Tag", "// lit-second", "exact"),
            Not("Cart.Tag", "// lit-second", ""),
            Has("Wheel.Spin", "// lit-item", "exact"),
            Has("Cart.Roll", "// decon-first", "exact"),
            Has("Wheel.Tag", "// decon-second", "exact"),
            Not("Cart.Tag", "// decon-second", ""),
            Has("Cart.Roll", "// record-first", "exact"),
            Has("Wheel.Tag", "// record-second", "exact"),
            Not("Cart.Tag", "// record-second", ""),
            Not("Wheel.Tag", "// record-base", ""),
            Has("Wheel.Tag", "// record-three", "exact"),
            Not("Cart.Tag", "// record-three", ""),
            Has("Wheel.Tag", "// literal-first", "exact"),
            Not("Cart.Tag", "// literal-first", ""),
            Has("Cart.Roll", "// literal-second", "exact"),
            Has("Cart.Roll", "// literal-name", "exact"),
            Has("Wheel.Tag", "// tuple-param", "exact"),
            Not("Cart.Tag", "// tuple-param", ""),
            Has("Cart.Tag", "// tuple-call", "exact"),
            Not("Wheel.Tag", "// tuple-call", ""),
            Has("Wheel.Tag", "// tuple-own", "exact"),
            Not("Cart.Tag", "// tuple-own", ""),
            Has("Wheel.Tag", "// tuple-await", "exact"),
            Not("Cart.Tag", "// tuple-await", ""),
            Has("Cart.Roll", "// tuple-element", "exact"),
            Not("Wheel.Tag", "// overloads", ""),
            Has("Cart.Roll", "// elem-param", "exact"),
            Has("Wheel.Spin", "// elem-item", "exact"),
            Has("Wheel.Tag", "// elem-field", "exact"),
            Not("Cart.Tag", "// elem-field", ""),
            Has("Wheel.Spin", "// elem-call", "exact"),
            Has("Cart.Tag", "// elem-own", "exact"),
            Not("Wheel.Tag", "// elem-own", ""),
            Has("Cart.Tag", "// elem-local", "exact"),
            Not("Wheel.Tag", "// elem-local", ""),
            Has("Wheel.Tag", "// elem-var", "exact"),
            Not("Cart.Tag", "// elem-var", ""),
            Has("Cart.Roll", "// var-pattern", "exact"),
            Has("Wheel.Tag", "// prop-var", "exact"),
            Not("Cart.Tag", "// prop-var", ""),
            Has("Cart.Tag", "// typed-prop-var", "exact"),
            Not("Wheel.Tag", "// typed-prop-var", ""),
        ],
    },
    Case {
        lang: "csharp-spec-deconstruction-across-files",
        files: &[
            (
                "Lib.cs",
                r#"namespace Lib
{
    public class Cart { public void Tag() {} }
    public class Wheel { public void Tag() {} }
    public record Pallet(Cart Top, Wheel Base);
    public class Hub
    {
        public void Deconstruct(out Wheel wheel, out Cart cart) { wheel = null; cart = null; }
    }
    public class Depot
    {
        public (Cart Front, Wheel Back) Pair() { return (null, null); }
    }
}
"#,
            ),
            (
                "P.cs",
                r#"using Lib;
class App
{
    Depot depot;
    void Park(Cart c, Wheel w) {}
    void Run(Pallet pallet, Hub hub)
    {
        var (c, w) = depot.Pair();
        w.Tag(); // far-tuple
        depot.Pair().Front.Tag(); // far-elem
        var (top, bottom) = pallet;
        bottom.Tag(); // far-record
        var (hw, hc) = hub;
        hc.Tag(); // far-method
    }
}
"#,
            ),
        ],
        checks: &[
            Has("Wheel.Tag", "// far-tuple", "exact"),
            Not("Cart.Tag", "// far-tuple", ""),
            Has("Cart.Tag", "// far-elem", "exact"),
            Not("Wheel.Tag", "// far-elem", ""),
            Has("Wheel.Tag", "// far-record", "exact"),
            Not("Cart.Tag", "// far-record", ""),
            Has("Cart.Tag", "// far-method", "exact"),
            Not("Wheel.Tag", "// far-method", ""),
        ],
    },
    Case {
        lang: "csharp-spec-lambda-inference",
        files: &[(
            "P.cs",
            r#"using System;
using System.Collections.Generic;
using System.Linq;
class Cart { public Wheel Spare = new Wheel(); public void Roll() {} public void Tag() {} public Wheel Axle() { return new Wheel(); } }
class Wheel { public void Spin() {} public void Tag() {} }
class Van : Cart { public new void Tag() {} }
class Lot { public List<Cart> Carts = new List<Cart>(); }
static class Marks { public static void Tag(this IEnumerable<Wheel> ws) {} }
static class Inf
{
    public static R Map<S, R>(S s, Func<S, R> f) { return f(s); }
    public static void Apply<T>(T t, Action<T> act) { act(t); }
    public static T Make<T>(Func<T> f) { return f(); }
    public static T Head<T>(List<T> xs) { return xs[0]; }
    public static List<R> Many<S, R>(S s, Func<S, R> f) { return new List<R> { f(s) }; }
    public static R Pick<R>(R fallback, Func<R> f) { return f(); }
    public static void Mix<S>(S s, Func<S> other, Action<S> act) { act(s); }
    public static Wheel Conv(Cart c) { return new Wheel(); }
    public static Wheel Two(Cart c) { return new Wheel(); }
    public static Cart Two(Wheel w) { return new Cart(); }
    public static void Take(List<Cart> xs) {}
    public static void Take(List<Wheel> xs) {}
}
class Depot<T>
{
    public void Each(Action<T> act) {}
    public R Turn<R>(Func<T, R> f) { return default; }
}
class Shop
{
    Wheel Local(Cart c) { return new Wheel(); }
    void Run(Cart cart, Wheel wheel, Van van, Lot lot, Depot<Wheel> depot)
    {
        Inf.Apply(wheel, x => x.Tag()); // param-action
        Inf.Apply(new Wheel(), x => x.Spin()); // param-new
        Inf.Map(cart, x => x.Axle()); // param-func
        depot.Each(x => x.Tag()); // param-class
        Inf.Mix(van, () => cart, x => x.Tag()); // param-open
        Inf.Map(cart, x => new Wheel()).Tag(); // out-new
        Inf.Make(() => new Cart()).Tag(); // out-make
        Inf.Map(cart, x => x.Axle()).Tag(); // out-call
        Inf.Map(cart, x => x.Spare).Tag(); // out-field
        Inf.Map(cart, x => x).Tag(); // out-param
        Inf.Map(cart, x => wheel).Tag(); // out-outer
        var w = Inf.Map(cart, x => new Wheel());
        w.Tag(); // out-local
        foreach (var m in Inf.Many(cart, x => new Wheel())) m.Tag(); // out-each
        depot.Turn(x => new Cart()).Tag(); // out-class
        Inf.Pick(van, () => cart).Tag(); // out-common
        Inf.Map(lot, l => l.Carts.Select(c => c.Spare)).Tag(); // out-projection
        Inf.Map(cart, Inf.Conv).Tag(); // group-static
        Inf.Map(cart, Local).Tag(); // group-bare
        Inf.Map(cart, Inf.Two).Tag(); // group-overloads
        Inf.Head(new List<Wheel> { wheel }).Tag(); // new-generic
        Inf.Head(new List<Cart>()).Tag(); // new-plain
        Inf.Take(new List<Wheel>()); // take
    }
}
"#,
        )],
        checks: &[
            Has("Wheel.Tag", "// param-action", "exact"),
            Not("Cart.Tag", "// param-action", ""),
            Has("Wheel.Spin", "// param-new", "exact"),
            Has("Cart.Axle", "// param-func", "exact"),
            Has("Wheel.Tag", "// param-class", "exact"),
            Not("Cart.Tag", "// param-class", ""),
            Not("Van.Tag", "// param-open", ""),
            Has("Wheel.Tag", "// out-new", "exact"),
            Not("Cart.Tag", "// out-new", ""),
            Has("Cart.Tag", "// out-make", "exact"),
            Not("Wheel.Tag", "// out-make", ""),
            Has("Wheel.Tag", "// out-call", "exact"),
            Not("Cart.Tag", "// out-call", ""),
            Has("Wheel.Tag", "// out-field", "exact"),
            Not("Cart.Tag", "// out-field", ""),
            Has("Cart.Tag", "// out-param", "exact"),
            Not("Wheel.Tag", "// out-param", ""),
            Has("Wheel.Tag", "// out-outer", "exact"),
            Not("Cart.Tag", "// out-outer", ""),
            Has("Wheel.Tag", "// out-local", "exact"),
            Not("Cart.Tag", "// out-local", ""),
            Has("Wheel.Tag", "// out-each", "exact"),
            Not("Cart.Tag", "// out-each", ""),
            Has("Cart.Tag", "// out-class", "exact"),
            Not("Wheel.Tag", "// out-class", ""),
            Has("Cart.Tag", "// out-common", "exact"),
            Not("Van.Tag", "// out-common", ""),
            Has("Wheel.Tag", "// group-static", "exact"),
            Not("Cart.Tag", "// group-static", ""),
            Has("Wheel.Tag", "// group-bare", "exact"),
            Not("Cart.Tag", "// group-bare", ""),
            Not("Cart.Tag", "// group-overloads", ""),
            Has("Wheel.Tag", "// new-generic", "exact"),
            Not("Cart.Tag", "// new-generic", ""),
            Has("Cart.Tag", "// new-plain", "exact"),
            Not("Wheel.Tag", "// new-plain", ""),
            Not("Wheel.Tag", "// out-projection", ""),
            Has("Marks.Tag", "// out-projection", "exact"),
            Has("Inf.Take(List<Wheel>)", "// take", "exact"),
            Not("Inf.Take(List<Cart>)", "// take", ""),
        ],
    },
    Case {
        lang: "csharp-spec-lambda-inference-across-files",
        files: &[
            (
                "Parts.cs",
                r#"namespace Lib
{
    public class Wheel { public void Tag() {} }
    public class Bolt { public void Tag() {} }
}
"#,
            ),
            (
                "Cart.cs",
                r#"namespace Lib
{
    public class Cart
    {
        public Bolt Pin = new Bolt();
        public Wheel Axle() { return new Wheel(); }
    }
}
"#,
            ),
            (
                "Inf.cs",
                r#"using System;
namespace Lib
{
    public static class Inf
    {
        public static R Map<S, R>(S s, Func<S, R> f) { return f(s); }
        public static void Apply<T>(T t, Action<T> act) { act(t); }
    }
}
"#,
            ),
            (
                "Conv.cs",
                r#"namespace Lib
{
    public static class Conv
    {
        public static Bolt ToBolt(Cart c) { return c.Pin; }
    }
}
"#,
            ),
            (
                "P.cs",
                r#"using Lib;
class App
{
    void Park(Wheel w, Bolt b) {}
    void Run(Cart cart, Wheel wheel)
    {
        Inf.Apply(wheel, x => x.Tag()); // far-param
        Inf.Map(cart, x => x.Axle()).Tag(); // far-call
        Inf.Map(cart, x => x.Pin).Tag(); // far-field
        Inf.Map(cart, Conv.ToBolt).Tag(); // far-group
    }
}
"#,
            ),
        ],
        checks: &[
            Has("Wheel.Tag", "// far-param", "exact"),
            Not("Bolt.Tag", "// far-param", ""),
            Has("Wheel.Tag", "// far-call", "exact"),
            Not("Bolt.Tag", "// far-call", ""),
            Has("Bolt.Tag", "// far-field", "exact"),
            Not("Wheel.Tag", "// far-field", ""),
            Has("Bolt.Tag", "// far-group", "exact"),
            Not("Wheel.Tag", "// far-group", ""),
        ],
    },
    Case {
        lang: "csharp-spec-call-names-its-own-variable",
        files: &[(
            "P.cs",
            r#"using System;
class Wheel { public void Tag() {} }
static class Inf
{
    public static T Id<T>(T t) { return t; }
    public static R Map<S, R>(S s, Func<S, R> f) { return f(s); }
}
class App
{
    void Run(Wheel wheel)
    {
        var w = Inf.Id(w);
        w.Tag(); // self-arg
        var v = Inf.Map(wheel, x => v);
        v.Tag(); // self-value
        Inf.Id(wheel).Tag(); // sane
    }
}
"#,
        )],
        checks: &[
            Has("Wheel.Tag", "// sane", "exact"),
            Not("Wheel.Tag", "// self-arg", ""),
            Not("Wheel.Tag", "// self-value", ""),
        ],
    },
    Case {
        lang: "csharp-spec-type-parameter-constraints",
        files: &[(
            "P.cs",
            r#"interface IRoll { void Roll(); }
interface ISpin { void Spin(); }
interface ITag { void Tag(); }
interface IMake<TSelf> { static abstract TSelf Create(); }
class Cart { public void Load() {} public void Tag() {} }
class Van : Cart, IRoll, ISpin { public void Roll() {} public void Spin() {} }
class Maker : IMake<Maker> { public static Maker Create() { return new Maker(); } }
static class Yard
{
    static void Both<T>(T t) where T : Cart, IRoll
    {
        t.Roll(); // both-iface
        t.Load(); // both-class
    }
    static void Three<T>(T t) where T : Cart, IRoll, ISpin { t.Spin(); } // both-third
    static void Hide<T>(T t) where T : Cart, ITag { t.Tag(); } // both-hide
    static void One<T, TSub>(TSub u) where TSub : T where T : Cart { u.Load(); } // chain-one
    static void Two<T, TSub>(TSub u) where TSub : T where T : Cart, IRoll { u.Roll(); } // chain-two
    static T Build<T>() where T : IMake<T> { return T.Create(); } // static-abstract
}
"#,
        )],
        checks: &[
            Has("IRoll.Roll", "// both-iface", "exact"),
            Has("Van.Roll", "// both-iface", "hierarchy"),
            Has("Cart.Load", "// both-class", "exact"),
            Has("ISpin.Spin", "// both-third", "exact"),
            Has("Cart.Tag", "// both-hide", "exact"),
            Not("ITag.Tag", "// both-hide", ""),
            Has("Cart.Load", "// chain-one", "exact"),
            Has("IRoll.Roll", "// chain-two", "exact"),
            Has("IMake.Create", "// static-abstract", "exact"),
            Has("Maker.Create", "// static-abstract", "hierarchy"),
        ],
    },
    Case {
        lang: "csharp-spec-nested-generic",
        files: &[(
            "P.cs",
            r#"class Cart { public void Tag() {} }
class Wheel { public void Tag() {} }
class Depot<TItem>
{
    public TItem Item;
    public Slot Front;
    public class Slot { public TItem Value; public TItem Get() { return Value; } public void Use() {} }
    public Slot Make() { return new Slot { Value = Item }; }
}
class Shop
{
    void Run(Depot<Cart> carts, Depot<Wheel>.Slot slot)
    {
        var s = new Depot<Wheel>.Slot();
        s.Value.Tag(); // nested-new
        slot.Value.Tag(); // nested-param
        slot.Get().Tag(); // nested-method
        carts.Make().Value.Tag(); // nested-result
        carts.Front.Value.Tag(); // nested-field
        slot.Use(); // own-param
        carts.Make().Use(); // own-result
    }
}
"#,
        )],
        checks: &[
            Has("Wheel.Tag", "// nested-new", "exact"),
            Not("Cart.Tag", "// nested-new", ""),
            Has("Wheel.Tag", "// nested-param", "exact"),
            Not("Cart.Tag", "// nested-param", ""),
            Has("Wheel.Tag", "// nested-method", "exact"),
            Has("Cart.Tag", "// nested-result", "exact"),
            Not("Wheel.Tag", "// nested-result", ""),
            Has("Cart.Tag", "// nested-field", "exact"),
            Not("Wheel.Tag", "// nested-field", ""),
            Has("Slot.Use", "// own-param", "exact"),
            Not("Depot.Use", "// own-param", ""),
            Has("Slot.Use", "// own-result", "exact"),
        ],
    },
    Case {
        lang: "csharp-spec-nullable-struct",
        files: &[(
            "P.cs",
            r#"class Probe { public void Read() {} }
struct Gauge { public Probe Value; public void Read() {} }
class Meter { public Probe Value; public void Read() {} }
class Panel
{
    void Run(Gauge? g, Gauge plain, Meter? m)
    {
        g.Value.Read(); // nullable-param
        Gauge? local = new Gauge();
        local.Value.Read(); // nullable-local
        plain.Value.Read(); // plain-struct
        m.Value.Read(); // nullable-class
        g?.Read(); // nullable-cond
    }
}
"#,
        )],
        checks: &[
            Has("Gauge.Read", "// nullable-param", "exact"),
            Not("Probe.Read", "// nullable-param", ""),
            Has("Gauge.Read", "// nullable-local", "exact"),
            Not("Probe.Read", "// nullable-local", ""),
            Has("Probe.Read", "// plain-struct", "exact"),
            Not("Gauge.Read", "// plain-struct", ""),
            Has("Probe.Read", "// nullable-class", "exact"),
            Not("Gauge.Read", "// nullable-class", ""),
            Has("Gauge.Read", "// nullable-cond", "exact"),
        ],
    },
    Case {
        lang: "csharp-spec-for-let-locals",
        files: &[(
            "P.cs",
            r#"using System.Collections.Generic;
using System.Linq;
class C1 { public void M() {} public C2 Next() { return new C2(); } }
class C2 { public void M() {} public bool Ok() { return true; } }
class K
{
    C2 y;
    void Run()
    {
        for (var i = new C1(); i != null; i = null) i.M(); // for-var
        for (C1 j = new C1(); j != null; j = null) { j.M(); } // for-explicit
        for (C1 y = new C1(); y != null; y = null) y.M(); // for-hides-field
        y.M(); // after-for
        var q = from c in new List<C1> { new C1() } let nx = c.Next() where nx.Ok() select nx; // let-call
        var q2 = from c in new List<C1> { new C1() } let w = c select w.Next(); // let-alias
    }
}
"#,
        )],
        checks: &[
            Has("C1.M", "// for-var", "exact"),
            Not("C2.M", "// for-var", ""),
            Has("C1.M", "// for-explicit", "exact"),
            Has("C1.M", "// for-hides-field", "exact"),
            Not("C2.M", "// for-hides-field", ""),
            Has("C2.M", "// after-for", "exact"),
            Not("C1.M", "// after-for", ""),
            Has("C2.Ok", "// let-call", "exact"),
            Has("C1.Next", "// let-alias", "exact"),
        ],
    },
    Case {
        lang: "csharp-spec-with-switch-type",
        files: &[(
            "P.cs",
            r#"using System;
class C1 { public void M() {} }
class C2 { public void M() {} }
record Person(C1 First, C2 Second);
class A { public virtual void N() {} }
class B : A { public override void N() {} public void OnlyB() {} }
class Holder { public C1 Inner; }
class K
{
    C2 s2;
    void Run(Person p, object o, A a, B b, int n)
    {
        var q = p with { First = new C1() };
        q.First.M(); // with-var
        (p with { Second = new C2() }).Second.M(); // with-recv
        var sw = o switch { B s1 => s1, _ => null };
        sw.OnlyB(); // switch-pattern
        var sm = o switch { Holder h => h.Inner, _ => null };
        sm.M(); // switch-member
        var sb = n switch { 0 => b, _ => a };
        sb.N(); // switch-base
        (n switch { 0 => new C1(), _ => throw new Exception() }).M(); // switch-throw
        var su = n switch { 0 => new C1(), _ => new C2() };
        su.M(); // switch-unrelated
        var sv = o switch { var s2 => s2, _ => null };
        sv.M(); // switch-var
    }
}
"#,
        )],
        checks: &[
            Has("C1.M", "// with-var", "exact"),
            Not("C2.M", "// with-var", ""),
            Has("C2.M", "// with-recv", "exact"),
            Has("B.OnlyB", "// switch-pattern", "exact"),
            Has("C1.M", "// switch-member", "exact"),
            Has("A.N", "// switch-base", "exact"),
            Has("B.N", "// switch-base", "hierarchy"),
            Has("C1.M", "// switch-throw", "exact"),
            Not("C1.M", "// switch-unrelated", ""),
            Not("C2.M", "// switch-unrelated", ""),
            Not("C2.M", "// switch-var", ""),
        ],
    },
    Case {
        lang: "csharp-spec-anonymous-type",
        files: &[(
            "P.cs",
            r#"class C1 { public void M() {} }
class C2 { public void M() {} }
class K
{
    void Run(C1 c)
    {
        var anon = new { Who = new C1(), What = new C2() };
        anon.Who.M(); // anon-who
        anon.What.M(); // anon-what
        var proj = new { c, Other = new C2() };
        proj.Other.M(); // anon-proj
        var one = new { Only = new C1() };
        one.Only.M(); // anon-one
    }
}
"#,
        )],
        checks: &[
            Has("C1.M", "// anon-who", "exact"),
            Not("C2.M", "// anon-who", ""),
            Has("C2.M", "// anon-what", "exact"),
            Not("C1.M", "// anon-what", ""),
            Has("C2.M", "// anon-proj", "exact"),
            Not("C2.M", "// anon-one", ""),
        ],
    },
    Case {
        lang: "csharp-spec-ref-return",
        files: &[(
            "P.cs",
            r#"class A { public void N() {} }
class Holder
{
    A[] arr = { new A() };
    public ref A RefGet() { return ref arr[0]; }
    public ref readonly A RoGet() { return ref arr[0]; }
    public ref A Slot => ref arr[0];
    public ref A this[int i] => ref arr[i];
}
class K
{
    void Run(Holder h)
    {
        h.RefGet().N(); // ref-call
        h.RoGet().N(); // ref-readonly
        ref A r = ref h.RefGet();
        r.N(); // ref-local
        ref var rv = ref h.RefGet();
        rv.N(); // ref-var
        var copy = h.RefGet();
        copy.N(); // ref-copy
        h.Slot.N(); // ref-prop
        h[0].N(); // ref-indexer
        ref readonly A ro = ref h.RoGet();
        ro.N(); // ref-ro-local
    }
}
"#,
        )],
        checks: &[
            Has("A.N", "// ref-call", "exact"),
            Has("A.N", "// ref-readonly", "exact"),
            Has("A.N", "// ref-local", "exact"),
            Has("A.N", "// ref-var", "exact"),
            Has("A.N", "// ref-copy", "exact"),
            Has("A.N", "// ref-prop", "exact"),
            Has("A.N", "// ref-indexer", "exact"),
            Has("A.N", "// ref-ro-local", "exact"),
        ],
    },
    Case {
        lang: "csharp-spec-operator-names",
        files: &[(
            "Ops.cs",
            r#"class C1 {}
class C2 {}
class Num
{
    public static Num operator +(Num a, Num b) => a;
    public static Num operator -(Num a) => a;
    public static Num operator -(Num a, Num b) => a;
    public static bool operator true(Num a) => true;
    public static bool operator false(Num a) => false;
    public static implicit operator C2(Num n) => null;
    public static explicit operator C1(Num n) => null;
}
"#,
        )],
        checks: &[
            Def("Num.op_Addition", "operator +(Num a, Num b)"),
            Def("Num.op_UnaryNegation", "operator -(Num a)"),
            Def("Num.op_Subtraction", "operator -(Num a, Num b)"),
            Def("Num.op_True", "operator true(Num a)"),
            Def("Num.op_Implicit", "implicit operator C2(Num n)"),
            Def("Num.op_Explicit", "explicit operator C1(Num n)"),
        ],
    },
    Case {
        lang: "csharp-spec-operator-uses",
        files: &[(
            "P.cs",
            r#"class C1 { public void M() {} }
class Num
{
    public static Num operator +(Num a, Num b) => a;
    public static Num operator -(Num a) => a;
    public static bool operator ==(Num a, Num b) => true;
    public static bool operator !=(Num a, Num b) => false;
    public static Num operator ++(Num a) => a;
    public void Ping() {}
}
class Other { public static Other operator +(Other a, Other b) => a; public void Ping() {} }
class Panel
{
    void Run(Num x, Num y, Other o, string s, int i)
    {
        var sum = x + y; // bin
        var neg = -x; // unary
        bool eq = x == y; // eq
        x++; // post
        var o2 = o + o; // other
        var t = s + "a"; // str
        var k = i + 1; // int
        if (x != null) { } // null-cmp
        sum.Ping(); // sum-type
        neg.Ping(); // neg-type
    }
}
"#,
        )],
        checks: &[
            Has("Num.op_Addition", "// bin", "exact"),
            Not("Num.op_Addition", "// other", ""),
            Not("Num.op_Addition", "// str", ""),
            Has("Num.op_UnaryNegation", "// unary", "exact"),
            Has("Num.op_Equality", "// eq", "exact"),
            Not("Num.op_Inequality", "// eq", ""),
            Has("Num.op_Increment", "// post", "exact"),
            Has("Num.op_Inequality", "// null-cmp", "exact"),
            Has("Num.Ping", "// sum-type", "exact"),
            Has("Num.Ping", "// neg-type", "exact"),
            Not("Other.Ping", "// sum-type", ""),
            Out("Panel.Run", "Num.op_Addition"),
            NoOut("Panel.Run", "string.op_Addition"),
            NoOut("Panel.Run", "int.op_Addition"),
        ],
    },
    Case {
        lang: "csharp-spec-conversion-uses",
        files: &[(
            "P.cs",
            r#"class C1 { public void M() {} }
class C2 { public void M() {} }
class Pt
{
    public static implicit operator C2(Pt p) => null;
    public static explicit operator C1(Pt p) => null;
}
class Money { public static implicit operator Money(decimal d) => null; }
class Res<T> { public static implicit operator Res<T>(T value) => null; }
class Panel
{
    Money Make(decimal d) { return d; } // ret-conv
    Res<C1> Wrap(C1 c) => c; // ret-generic
    Res<C1> Same(Res<C1> r) { return r; } // ret-same
    void Run(Pt pt, Money m, decimal d, object o)
    {
        C2 a = pt; // decl-imp
        C1 b = (C1)pt; // cast-exp
        C2 c = (C2)pt; // cast-imp
        Money m2 = d; // decl-target
        Money m3 = m; // decl-same
        C1 e = (C1)o; // cast-object
        a.M(); // a-type
    }
}
"#,
        )],
        checks: &[
            Has("Pt.op_Implicit", "// decl-imp", "exact"),
            Has("Pt.op_Explicit", "// cast-exp", "exact"),
            Not("Pt.op_Implicit", "// cast-exp", ""),
            Has("Pt.op_Implicit", "// cast-imp", "exact"),
            Not("Pt.op_Explicit", "// cast-imp", ""),
            Has("Money.op_Implicit", "// decl-target", "exact"),
            Not("Money.op_Implicit", "// decl-same", ""),
            Has("Money.op_Implicit", "// ret-conv", "exact"),
            Has("Res.op_Implicit", "// ret-generic", "probable"),
            Not("Res.op_Implicit", "// ret-same", ""),
            Not("Pt.op_Explicit", "// cast-object", ""),
            Has("C2.M", "// a-type", "exact"),
        ],
    },
    Case {
        lang: "csharp-spec-operator-partial-signature",
        files: &[(
            "P.cs",
            r#"class C1 {}
class Num
{
    public static Num operator +(Num a, Num b) => a;
    public static Num operator +(Num a, C1 b) => a;
    public static Num operator +(C1 a, Num b) => b;
}
class Panel
{
    void Run(Num x, Num y, C1 c)
    {
        var p = x + y; // nn
        var q = x + c; // nc
        var r = c + x; // cn
    }
}
"#,
        )],
        checks: &[
            Has("Num.op_Addition(C1)", "// nc", "exact"),
            Has("Num.op_Addition(C1)", "// cn", "exact"),
            Not("Num.op_Addition(C1)", "// nn", ""),
            Has("Num.op_Addition(Num)", "// nn", "exact"),
            Not("Num.op_Addition(Num)", "// nc", ""),
            Has("Num.op_Addition(Num, C1)", "// nc", "exact"),
            Not("Num.op_Addition(Num, C1)", "// cn", ""),
            Def("Num.op_Addition(C1)", "operator +(C1 a, Num b)"),
        ],
    },
    Case {
        lang: "csharp-spec-extension-framework-receiver",
        files: &[(
            "P.cs",
            r#"using System.Collections.Generic;
public interface IRepoI { }
public class C1 { }
public class Bag : List<C1> { }
public static class Ext
{
    public static void Seq<T>(this IEnumerable<T> xs) { }
    public static void Find(this IEnumerable<C1> xs, string s) { }
    public static void Ints(this IEnumerable<int> xs) { }
}
public static class ExtA { public static void Tag(this IRepoI r) { } }
public static class ExtB { public static void Tag(this IEnumerable<C1> xs) { } }
class Run
{
    List<C1> field;
    void Go(List<C1> l, C1[] arr, Dictionary<string, C1> d, Bag bag, IEnumerable<C1> e, List<int> ints, string s)
    {
        l.Seq(); // l-seq
        arr.Seq(); // arr-seq
        d.Seq(); // d-seq
        bag.Seq(); // bag-seq
        e.Seq(); // e-seq
        field.Seq(); // field-seq
        s.Seq(); // s-seq
        new List<int>().Seq(); // new-seq
        l.Find("x"); // l-find
        ints.Ints(); // ints
        l.Tag(); // l-tag
    }
}
"#,
        )],
        checks: &[
            Has("Ext.Seq", "// l-seq", "exact"),
            Has("Ext.Seq", "// arr-seq", "exact"),
            Has("Ext.Seq", "// d-seq", "exact"),
            Has("Ext.Seq", "// bag-seq", "exact"),
            Has("Ext.Seq", "// e-seq", "exact"),
            Has("Ext.Seq", "// field-seq", "exact"),
            Has("Ext.Seq", "// new-seq", "exact"),
            Has("Ext.Seq", "// s-seq", "exact"),
            Has("Ext.Find", "// l-find", "probable"),
            Has("Ext.Ints", "// ints", "exact"),
            Has("ExtB.Tag", "// l-tag", "exact"),
            Not("ExtA.Tag", "// l-tag", ""),
        ],
    },
    Case {
        lang: "csharp-spec-decl-long-attribute",
        files: &[(
            "Ext.cs",
            r#"using System.Collections.Generic;
using System.Linq;
namespace App;
public class Row { public int Id; }
public static class RowExt
{
    [System.Diagnostics.CodeAnalysis.SuppressMessage("Microsoft.Design", "CA1062:ValidateArgumentsOfPublicMethods", Justification = "checked by the caller")]
    public static IQueryable<Row> Neither(this IQueryable<Row> query, int c) => query;
    public static IQueryable<Row> Either(this IQueryable<Row> query, int c) => query;
    [System.Diagnostics.CodeAnalysis.SuppressMessage("Microsoft.Design", "CA1062:ValidateArgumentsOfPublicMethods", Justification = "checked by the caller")]
    public static T Pick<T>(this IEnumerable<T> xs, int c) => default;
}
public class Other { public static IQueryable<Row> Neither(IQueryable<Row> q, int c) => q; }
public class Repo
{
    void Run(IQueryable<Row> q, List<Row> rows)
    {
        q.Neither(1); // n-long
        q.Either(1); // e-short
        rows.Pick(2).Id.ToString(); // p-long
    }
}
"#,
        )],
        checks: &[
            Has("RowExt.Neither", "// n-long", "extension"),
            Has("RowExt.Either", "// e-short", "exact: extension"),
            Has("RowExt.Pick", "// p-long", "extension"),
            Not("Other.Neither", "// n-long", ""),
        ],
    },
    Case {
        lang: "csharp-spec-extension-queryable-ternary",
        files: &[
            (
                "Ext.cs",
                r#"using System.Linq;
namespace App.Item;
public class Row { }
public static class FilterExt
{
    // A signature longer than the stored 120 characters is cut after the first parameters.
    public static IQueryable<Row> Neither(
        this IQueryable<Row> query,
        System.Action<Row, Row> context,
        System.Linq.Expressions.Expression<System.Func<Row, bool>> condition) => query;
    public static IQueryable<Row> Either(this IQueryable<Row> query, int c) => query;
}
"#,
            ),
            (
                "Repo.cs",
                r#"using System.Linq;
using Row = App.Item.Row;
namespace App.Item;
public class Repo
{
    IQueryable<Row> Translate(IQueryable<Row> baseQuery, bool cond, int x)
    {
        baseQuery = cond ? baseQuery.Either(x) : baseQuery.Neither(null, null); // tern
        return baseQuery;
    }
}
"#,
            ),
        ],
        checks: &[
            Has("FilterExt.Neither", "// tern", "extension"),
            Has("FilterExt.Either", "// tern", "extension"),
        ],
    },
    Case {
        lang: "csharp-spec-extension-inference",
        files: &[(
            "P.cs",
            r#"using System;
using System.Collections.Generic;
class C1 { public void M() {} }
class C2 { public void M() {} public C1 Make() => null; }
static class SeqExt
{
    public static IEnumerable<R> Sel<T, R>(this IEnumerable<T> xs, Func<T, R> f) => null;
    public static T Head<T>(this IEnumerable<T> xs) => default;
}
static class G { public static T First1<T>(IEnumerable<T> xs) => default; }
class Run
{
    void Go(List<C2> l, C1[] arr)
    {
        foreach (var r in l.Sel(x => x.Make())) r.M(); // sel
        l.Head().M(); // head
        arr.Head().M(); // arr-head
        G.First1(l).M(); // first1
        SeqExt.Head(l).M(); // static-form
        l.Sel(x => { x.M(); return 1; }); // lam
    }
}
"#,
        )],
        checks: &[
            Has("C1.M", "// sel", "exact"),
            Not("C2.M", "// sel", ""),
            Has("C2.M", "// head", "exact"),
            Has("C1.M", "// arr-head", "exact"),
            Has("C2.M", "// first1", "exact"),
            Has("C2.M", "// static-form", "exact"),
            Has("C2.M", "// lam", "exact"),
            Not("C1.M", "// lam", ""),
        ],
    },
    Case {
        lang: "csharp-spec-query-pattern",
        files: &[(
            "P.cs",
            r#"using System;
using System.Collections;
using System.Collections.Generic;
using System.Linq;
class C1 { public C2 Next() => null; }
class C2 { public bool Ok() => true; public void M() {} }
class Cust<T>
{
    public T V;
    public Cust<T> Where(Func<T, bool> p) => this;
    public Cust<R> Select<R>(Func<T, R> f) => null;
}
class Own : IEnumerable<C2>
{
    public IEnumerator<C2> GetEnumerator() => null;
    IEnumerator IEnumerable.GetEnumerator() => null;
}
class Run
{
    void Go(Cust<C1> cu, List<C1> l, Own own)
    {
        var q = from c in cu where c.Next().Ok() select c; // q-where
        var s = from c in cu select c.Next(); // q-select
        var t = from c in l where c.Next().Ok() select c; // q-list
        foreach (var o in own) o.M(); // own-foreach
    }
}
"#,
        )],
        checks: &[
            Has("Cust.Where", "// q-where", "exact"),
            Has("C2.Ok", "// q-where", "exact"),
            Not("Cust.Select", "// q-where", ""),
            Has("Cust.Select", "// q-select", "exact"),
            Has("C1.Next", "// q-select", "exact"),
            Not("Cust.Where", "// q-list", ""),
            Has("C2.Ok", "// q-list", "exact"),
            Has("C2.M", "// own-foreach", "exact"),
        ],
    },
    Case {
        lang: "csharp-spec-extension-blocks",
        files: &[(
            "P.cs",
            r#"using System.Collections.Generic;
public class Target { public void Own() {} }
public class Other { public void Bump() {} }
public static class ExtBlock
{
    extension(Target t)
    {
        public void Bump() { t.Own(); } // own-in-block
        public int Twice(int n) => n;
        public static Target Make() => null;
    }
    extension<T>(List<T> xs)
    {
        public T Head2() => default;
    }
}
class Run
{
    void Go(Target t, Other o, List<Target> ts)
    {
        t.Bump(); // ext-call
        o.Bump(); // other-call
        t.Twice(2); // ext-arg
        Target.Make(); // ext-static
        ts.Head2().Own(); // ext-generic
    }
}
"#,
        )],
        checks: &[
            Has("ExtBlock.Bump", "// ext-call", "exact"),
            Not("ExtBlock.Bump", "// other-call", ""),
            Has("ExtBlock.Twice", "// ext-arg", "exact"),
            Has("ExtBlock.Make", "// ext-static", "exact"),
            Has("Target.Own", "// own-in-block", "exact"),
            Has("Target.Own", "// ext-generic", "exact"),
            Has("Other.Bump", "// other-call", "exact"),
        ],
    },
    Case {
        lang: "csharp-spec-dynamic-receiver",
        files: &[(
            "P.cs",
            r#"class Dyn { public void DM(int x) {} public void DM(string x) {} }
class Other { public void DM(int x) {} }
class Run
{
    dynamic field;
    void Go(dynamic p)
    {
        dynamic d = new Dyn();
        d.DM(1); // dyn-local
        p.DM(2); // dyn-param
        field.DM(3); // dyn-field
        var v = new Dyn();
        v.DM(4); // static-typed
    }
}
"#,
        )],
        checks: &[
            Has("Dyn.DM(int)", "// dyn-local", "probable"),
            Has("Other.DM", "// dyn-local", "probable"),
            Has("Dyn.DM(int)", "// dyn-param", "probable"),
            Has("Dyn.DM(int)", "// dyn-field", "probable"),
            Not("Dyn.DM(string)", "// dyn-local", "exact"),
            Has("Dyn.DM(int)", "// static-typed", "exact"),
            Not("Other.DM", "// static-typed", ""),
        ],
    },
    Case {
        lang: "csharp-base-with-arguments",
        files: &[(
            "V.cs",
            r#"namespace N {
record Person3(string Name) { public virtual void Hi() {} }
record Emp3(string Name) : Person3(Name);
class Person5(string n) { public void Hi5() {} }
class Emp5(string n) : Person5(n), System.IDisposable { public void Dispose() {} }
class Other { public void Hi() {} }
class Use3 {
    void F(Emp3 e, Emp5 g, Other o) {
        e.Hi(); // rec-base
        g.Hi5(); // cls-base
        o.Hi(); // other
    }
}
}
"#,
        )],
        checks: &[
            Has("Person3.Hi", "// rec-base", "inherited by Emp3"),
            Def("Emp3", "Emp3 : Person3`"),
            NoOut("Emp3", "Person3(Name)"),
            NoOut("Emp5", "Person5, n"),
            Has("Person5.Hi5", "// cls-base", "inherited by Emp5"),
            Not("Person3.Hi", "// other", ""),
            Has("Other.Hi", "// other", "exact"),
        ],
    },
    // Checked with dotnet 11: each line binds as listed here.
    Case {
        lang: "csharp-rules-values",
        files: &[(
            "Vals.cs",
            r#"using System;
using System.Collections.Generic;
using System.Linq;
using System.Threading.Tasks;
namespace Vals {
public enum Media { Video, Audio }
public class Item {
    public Item Own() => this;
    public void Hi() {}
    public string Text(int a) => "";
    public override string ToString() => "";
}
public class Video : Item {}
public static class Ext {
    public static int Mark(this Item i, int t) => t;
    public static int Shout(this string s) => 0;
    public static int Count2(this IEnumerable<Item> xs) => 0;
    public static T? First1<T>(this IReadOnlyList<T>? s) => default;
    extension(Math) { public static int Twice(int x) => 2 * x; }
}
public interface IPre<in T> where T : notnull { Task Process(T request, int t); }
public class Pipe<T> where T : notnull {
    private readonly IEnumerable<IPre<T>> _pre = null!;
    public async Task Run(T request) {
        foreach (var p in _pre) { await p.Process(request, 1).ConfigureAwait(false); } // open-field
    }
}
public class Bag<T> where T : Item {
    private List<T> _all = new();
    void Each() { foreach (var x in _all) x.Hi(); } // bounded-element
}
public interface IGet { Item Get(int id); T Get<T>(int id) where T : class; }
public interface IFetch {}
public interface IFetch<T> : IFetch { int Fetch(T item); }
public class ItemFetch : IFetch<Item> { public int Fetch(Item item) => 1; }
public class Take {
    private static void ByList(IReadOnlyList<string> names, int n) {}
    private static int Pick(List<Item> xs) => 0;
    private static int Pick(IEnumerable<Item> xs) => 1;
    async Task<IEnumerable<Item>> Load() { await Task.Yield(); return Array.Empty<Item>(); }
    async Task Go(Item a, IEnumerable<Item> xs, IReadOnlyList<Item> ro, Tuple<int, Item> pair, IGet get, IFetch<Item> f) {
        var parent = a.Own() ?? a;
        parent.Mark(1); // named-parent
        Array.Empty<Item>().Count2(); // empty-array
        Enumerable.Empty<Item>().Count2(); // empty-seq
        (await Load()).ToList().Count2(); // awaited-list
        Math.Twice(3); // static-extension
        xs.Where(x => x != a).First().Hi(); // first-element
        pair.Item2.Hi(); // tuple-item
        get.Get(3).Hi(); // non-generic-get
        f.Fetch(a); // same-name-generic
        ro.First1(); // own-first
        xs.Select(x => x.Text(1)).First().Shout(); // selected-text
        ByList(xs.Select(x => x.Text(2)).ToList(), xs.Count() - 1); // list-argument
        Pick(xs.Where(x => x != a)); // pick-seq
        Pick(xs.Where(x => x != a).ToList()); // pick-list
        Media.Video.ToString(); // enum-value
        Guid.NewGuid().ToString(); // outside-value
    }
}
}
"#,
        )],
        checks: &[
            Has("IPre.Process", "// open-field", "exact"),
            Has("Item.Hi", "// bounded-element", "exact"),
            Has("Ext.Mark", "// named-parent", "exact"),
            Has("Ext.Count2", "// empty-array", "exact"),
            Has("Ext.Count2", "// empty-seq", "exact"),
            Has("Ext.Count2", "// awaited-list", "exact"),
            Has("Ext.Twice", "// static-extension", "exact"),
            Has("Item.Hi", "// first-element", "exact"),
            Has("Item.Hi", "// tuple-item", "exact"),
            Has("Item.Hi", "// non-generic-get", "exact"),
            Has("ItemFetch.Fetch", "// same-name-generic", "hierarchy"),
            Has("Ext.First1", "// own-first", "exact"),
            Has("Ext.Shout", "// selected-text", "exact"),
            Has("Take.ByList", "// list-argument", "exact"),
            Has("Take.Pick(IEnumerable<Item>)", "// pick-seq", "exact"),
            Not("Take.Pick(List<Item>)", "// pick-seq", ""),
            Has("Take.Pick(List<Item>)", "// pick-list", "exact"),
            Not("Take.Pick(IEnumerable<Item>)", "// pick-list", ""),
            Not("Item.ToString", "// enum-value", ""),
            Not("Item.ToString", "// outside-value", ""),
        ],
    },
    // A property without a body is a member like one with it, found by its bare name.
    Case {
        lang: "csharp-auto-properties",
        files: &[
            (
                "Order.cs",
                r#"using System;
using System.Text.Json.Serialization;
namespace Shop {
public class Order {
    public int KindId { get; set; }
    [JsonIgnore]
    [Obsolete("StoreId")]
    public int StoreId
    {
        get;
        set;
    }
    private readonly int _limit = 5;
    public event EventHandler Closed;
    public bool Hosted { get; set; }
    public decimal Total => _limit * 2;
    public string Uri() => Hosted ? "a" : "b";
}
public class Cart { public decimal Total { get; set; } }
public record Line(string Sku, int Count);
public enum State { Open, Shut }
}
"#,
            ),
            (
                "Repo.cs",
                r#"namespace Shop {
public class Repo {
    public bool Is(Order o) => o.Hosted; // hosted
    public decimal Sum(Order o) => o.Total; // of order
    public decimal Add(Cart c) => c.Total; // of cart
}
}
"#,
            ),
            // More owners than a bare field name may have.
            (
                "Many.cs",
                "namespace Shop {\nclass A1 { public int RowKey { get; set; } }\nclass A2 { public int RowKey { get; set; } }\nclass A3 { public int RowKey { get; set; } }\nclass A4 { public int RowKey { get; set; } }\nclass A5 { public int RowKey { get; set; } }\nclass A6 { public int RowKey { get; set; } }\nclass A7 { public int RowKey { get; set; } }\nclass Reads { int R(A7 a) => a.RowKey; }\n}\n",
            ),
        ],
        checks: &[
            Out("Order.cs", "- 5 `public int KindId { get; set; }`"),
            Out("Order.cs", "- 6-12 `public int StoreId { get; set; }`"),
            Out("Order.cs", "`public event EventHandler Closed;`"),
            Out("Order.cs", "`private readonly int _limit = 5;`"),
            Out("Order.cs", "[Line]\n- 20 `(string Sku, int Count)`"),
            Def("Sku", "[Line] `(string Sku, int Count)`"),
            Out("Order.cs", "`public decimal Total`"),
            Out("Order", "KindId:5, StoreId:6"),
            Out("Order", "Closed:14, Hosted:15"),
            Out("State", "Open:21, Shut:21"),
            Def(
                "Order.StoreId",
                "[Order] `public int StoreId { get; set; }`",
            ),
            Def("Hosted", "[Order] `public bool Hosted"),
            Has("Hosted", "Hosted ? \"a\"", "exact: access: Order"),
            Has("Hosted", "// hosted", "exact: access: Order"),
            Def("Total", "[Order] `public decimal Total`"),
            Def("Total", "[Cart] `public decimal Total { get; set; }`"),
            Has("Total", "// of order", "exact: access: Order"),
            Has("Total", "// of cart", "exact: access: Cart"),
            Def("RowKey", "[A7] `public int RowKey"),
            Has("RowKey", "a.RowKey", "exact: access: A7"),
        ],
    },
    // A member of any class may be named like a type; the type's own uses stay.
    Case {
        lang: "csharp-type-and-member-of-one-name",
        files: &[
            (
                "Order.cs",
                r#"namespace Shop {
public class Order { public int Id { get; set; } public static int Max = 1; public void Close() {} }
public class Repo {
    private Order _last = new Order(); // f-field
    public Order Load(int id) => _last; // f-return
    public void Save(Order order) { } // f-param
    public int Top() => Order.Max; // f-static
}
}
"#,
            ),
            (
                "Startup.cs",
                "namespace Shop {\npublic class Startup { public int Order => 1; }\npublic class Paid {\n    public Order Order { get; set; }\n    public void End() { Order.Close(); } // f-color\n}\npublic class Late : Paid { public int No() => Order.Id; } // f-below\n}\n",
            ),
        ],
        checks: &[
            Def("Order", "type Order"),
            Def("Order", "[Startup] `public int Order`"),
            Has("Order", "// f-field", "exact"),
            Has("Order", "// f-return", "exact: return"),
            Has("Order", "// f-param", "exact: param"),
            Has("Order", "// f-static", "exact: static"),
            // Color Color (§12.8.7.2): the property, or the type through it.
            Has("Order", "// f-color", "exact: access: Paid"),
            Has("Order", "// f-below", "probable: static"),
        ],
    },
    // Where a value, a constant or another enum's member goes by the type's name.
    Case {
        lang: "csharp-names-that-only-look-like-the-type",
        files: &[(
            "Link.cs",
            r#"namespace Shop {
public class Order { public int Id { get; set; } }
public enum Kind { Order, Item }
public class Other { public int Zed; }
public class Line {
    [ForeignKey(nameof(Order))] // n-nameof
    public int OrderId { get; set; }
    public Order Order { get; set; }
    public class Inner { int K() => Order.Id; } // n-nested
}
public class Use {
    int A(Kind k) => k switch { Kind.Order => 1, _ => 0 }; // n-arm
    bool B(Kind k) => k is Kind.Order; // n-enum
    bool C(string s) => s is "Order"; // n-string
    int D(Other Order) { return Order.Zed; } // n-param
    string E(int Order) => nameof(Order); // n-nameof-param
}
public class Codes { const int Order = 3; bool F(int x) => x is Order; } // n-const
}
"#,
        )],
        checks: &[
            Has("Order", "// n-nameof", "probable: nameof"),
            Has("Order", "// n-nested", "probable: static"),
            Not("Order", "// n-arm", ""),
            Not("Order", "// n-enum", ""),
            Not("Order", "// n-string", ""),
            Not("Order", "// n-param", ""),
            Not("Order", "// n-nameof-param", ""),
            Has("Order", "// n-const", "probable: is"),
            Has("Kind", "// n-arm", "exact: param"),
        ],
    },
    Case {
        lang: "vb-type-and-member-of-one-name",
        files: &[(
            "Paid.vb",
            r#"Public Class Order
    Public Sub Close()
    End Sub
    Public Shared Sub Make()
    End Sub
End Class
Public Class Startup
    Public ReadOnly Property Order As Integer
        Get
            Return 1
        End Get
    End Property
End Class
Public Class Paid
    Public Property Order As Order ' v-field
    Public Sub Finish()
        Order.Close() ' v-color
    End Sub
End Class
Public Class Uses
    Public Sub Other(order As Paid)
        order.Finish() ' v-param
    End Sub
    Public Function Load() As Order ' v-return
        Order.Make() ' v-static
    End Function
End Class
"#,
        )],
        checks: &[
            Has("Order", "' v-field", "exact"),
            Not("Order", "' v-color", "exact: static"),
            Not("Order", "' v-param", ""),
            Has("Order", "' v-return", "exact: return"),
            Has("Order", "' v-static", "exact: static"),
        ],
    },
    // A type named where nothing declares a value of it: a registration, an operand, a pattern.
    Case {
        lang: "csharp-type-uses-outside-declarations",
        files: &[(
            "Startup.cs",
            r#"using System;
using System.Collections.Generic;
namespace Shop {
public interface IStore { void Place(); }
public class Store : IStore { void IStore.Place() {} public static int Max = 3; }
public class Late : List<Store> {} // u-base
public class Startup {
    [Plug(typeof(Store))] // u-attribute
    public void Run(Services s, object o) {
        s.AddScoped<IStore, Store>(); // u-generic
        s.AddScoped(typeof(IStore), typeof(Store)); // u-typeof
        s.Get<IStore>().Place(); // u-resolve
        if (o is Store) { } // u-is
        var d = default(Store); // u-default
        var n = nameof(Store); // u-nameof
        var m = Store.Max; // u-static
        var q = o switch { Store { } => 1, _ => 0 }; // u-pattern
        Other(o); // u-none
    }
    void Other<T>(T t) where T : Store {} // u-where
    void Other(object store) {}
}
}
"#,
        )],
        checks: &[
            Has("IStore", "// u-generic", "exact: type argument"),
            Has("IStore", "// u-typeof", "exact: typeof"),
            Has("IStore", "// u-resolve", "exact: type argument"),
            Has("Store", "// u-base", "exact: type argument"),
            Has("Store", "// u-attribute", "exact: typeof"),
            Has("Store", "// u-generic", "exact: type argument"),
            Has("Store", "// u-is", "exact: is"),
            Has("Store", "// u-default", "exact: default"),
            Has("Store", "// u-nameof", "exact: nameof"),
            Has("Store", "// u-static", "exact: static"),
            Has("Store", "// u-pattern", "exact: pattern"),
            Has("Store", "// u-where", "exact"),
            Not("Store", "// u-none", ""),
        ],
    },
    // `e.Order.Status`: `Order` is the property's value there, not the type it is named like.
    Case {
        lang: "csharp-property-named-like-its-type",
        files: &[(
            "Paid.cs",
            r#"namespace Shop {
public enum Kind { New, Old }
public class Order {
    public int Status { get; set; }
    public static int Max = 1;
    public class Limits { public static int Top = 2; }
}
public class Paid { public Order Order { get; } = new(); }
public class Other { public Shut Order { get; } = new(); }
public class Shut { public int Status { get; set; } }
public class Handler {
    private readonly Paid _last = new();
    public bool A(Paid e) => e.Order.Status == 1; // c-param
    public bool B() => _last.Order.Status == 2; // c-field
    public bool C() => _last?.Order?.Status == 2; // c-conditional
    public void D(Paid e) { e.Order.Status = 5; } // c-write
    public bool E(Other o) => o.Order.Status == 1; // c-other
    public int F() => Shop.Order.Max; // c-qualified
    public int G() => Order.Limits.Top; // c-nested
    public bool H(object o) => o is Shop.Kind.Old; // c-enum
}
}
"#,
        )],
        checks: &[
            Has("Order.Status", "// c-param", "exact: access: Order (field"),
            Has("Order.Status", "// c-field", "exact: access: Order (field"),
            Has(
                "Order.Status",
                "// c-conditional",
                "exact: access: Order (field",
            ),
            Has("Order.Status", "// c-write", "exact: access: Order (field"),
            Not("Order.Status", "// c-other", ""),
            Has("Order.Max", "// c-qualified", "exact"),
            Has("Limits.Top", "// c-nested", "exact"),
            Has("Kind.Old", "// c-enum", "exact"),
        ],
    },
    // C# 15.2.8: a class's primary constructor parameters are no members; a record's are.
    Case {
        lang: "csharp-primary-constructor-parameters",
        files: &[(
            "S.cs",
            r#"namespace N;
public class OrderService(IRepo repo, int max) : Base(repo)
{
    public string Title { get; set; } = "";
    (int A, int B) pair;
}
public record Line(int Number);
"#,
        )],
        checks: &[
            NoOut("S.cs", "S.cs:2 [OrderService]"),
            NoOut("OrderService", "repo:2"),
            Out("OrderService", "Title"),
            Out("OrderService", "pair"),
            Out("Line.Number", "S.cs:7"),
        ],
    },
    // A method of the name hides no property of it.
    Case {
        lang: "csharp-property-beside-a-method-of-its-name",
        files: &[(
            "A.cs",
            r#"namespace N;
public class Author { public string Name { get; set; } }
public class Helper {
    string Name(string x) => x;
    string Q() => Name("h"); // m-call
}
public class Use {
    public string C(Author a) => a.Name; // p-read
}
"#,
        )],
        checks: &[
            Def("Name", "public string Name { get; set; }"),
            Def("Name", "string Name(string x)"),
            Has("Name", "// m-call", "exact: Helper"),
            Has("Name", "// p-read", "exact: access: Author"),
        ],
    },
    Case {
        lang: "sql-tsql-table-keeps-every-column",
        files: &[(
            "orders.sql",
            "CREATE TABLE [dbo].[Orders] (\n    [Id]      INT IDENTITY(1,1) NOT NULL,\n    [Created] DATETIME2 (7)     NOT NULL,\n    [Notes]   NVARCHAR (MAX)    NULL, -- the last column\n    CONSTRAINT [PK_Orders] PRIMARY KEY CLUSTERED ([Id] ASC)\n);\nGO\n",
        )],
        checks: &[
            Out("Orders", "orders.sql:1-6 "),
            Def("Orders.Created", "orders.sql:3"),
            Def("Orders.Notes", "orders.sql:4"),
        ],
    },
    Case {
        lang: "sql-tsql-routine-spans-its-batch",
        files: &[(
            "procs.sql",
            "CREATE TYPE [dbo].[IdList] AS TABLE (\n    [Id] INT NOT NULL\n);\nGO\nCREATE PROCEDURE [dbo].[Order_Close]\n    @Type TINYINT,\n    @Ids [dbo].[IdList] READONLY,\n    @At DATETIME2(7) = NULL\nAS\n    SET NOCOUNT ON\n    IF @Type = 0 RETURN\n    UPDATE o SET o.Closed = @At FROM [dbo].[Orders] o -- closes\n    EXEC [dbo].[Audit_Write] @Type -- writes\nGO\nCREATE OR ALTER PROCEDURE dbo.Order_Reopen @Id INT\nAS\nBEGIN\n    BEGIN TRY\n        EXEC @rc = dbo.Audit_Write @Id -- again\n    END TRY\n    BEGIN CATCH\n        THROW\n    END CATCH\nEND\nGO\nCREATE TRIGGER dbo.Order_Audit ON dbo.Orders\nAFTER INSERT, UPDATE\nAS\nBEGIN\n    INSERT INTO dbo.Log (Id) SELECT Id FROM inserted\nEND\nGO\nCREATE PROCEDURE dbo.Audit_Write @Type INT AS SELECT 1\nGO\nCREATE TABLE dbo.Orders (Id INT);\n",
        )],
        checks: &[
            Out("Order_Close", "# Order_Close — 1 def(s)"),
            Out("Order_Close", "procs.sql:5-13 "),
            Out("Order_Reopen", "# Order_Reopen — 1 def(s)"),
            Out("Order_Reopen", "procs.sql:15-24 "),
            Out("Order_Audit", "procs.sql:26-31 "),
            Has("Audit_Write", "-- writes", "exact"),
            Has("Audit_Write", "-- again", "exact"),
            Out("Audit_Write", "`dbo.Order_Close`"),
            Has("Orders", "-- closes", "exact"),
            Has("Orders", "CREATE TRIGGER dbo.Order_Audit", "exact"),
            Has("IdList", "@Ids [dbo].[IdList]", ""),
        ],
    },
    Case {
        lang: "sql-postgres-perform-call-assignment-trigger-function",
        files: &[(
            "fns.sql",
            "CREATE FUNCTION write_audit(p bigint) RETURNS void LANGUAGE sql AS $$ SELECT 1 $$;\nCREATE FUNCTION next_no(p int) RETURNS int LANGUAGE sql AS 'SELECT 1';\nCREATE FUNCTION audit_row() RETURNS trigger AS $$\nDECLARE v int;\nBEGIN\n    v := next_no(5);\n    PERFORM write_audit(NEW.id);\n    RETURN NEW;\nEND;\n$$ LANGUAGE plpgsql;\nCREATE TRIGGER trg AFTER INSERT ON customers FOR EACH ROW EXECUTE FUNCTION audit_row();\nCREATE PROCEDURE rebuild(p int) LANGUAGE plpgsql AS $body$\nBEGIN\n    DELETE FROM x;\nEND;\n$body$;\nDO $$ BEGIN CALL rebuild(2); END $$;\n",
        )],
        checks: &[
            Has("next_no", "v := next_no(5)", "exact"),
            Has("write_audit", "PERFORM write_audit", "exact"),
            Out("write_audit", "in `audit_row`"),
            Has("audit_row", "EXECUTE FUNCTION audit_row", "exact"),
            Has("rebuild", "CALL rebuild(2)", "exact"),
            Out("rebuild", "fns.sql:12-16 "),
        ],
    },
    Case {
        lang: "sql-routine-named-in-host-strings",
        files: &[
            (
                "schema.sql",
                "CREATE TABLE dbo.Account (Id INT);\nGO\nCREATE PROCEDURE dbo.Account_Close @Id INT\nAS\nBEGIN\n    DELETE FROM dbo.Account WHERE Id = @Id\nEND\nGO\nCREATE PROCEDURE dbo.Refresh AS SELECT 1\nGO\n",
            ),
            (
                "Repo.cs",
                "class Repo {\n    void A(Db c) { c.Execute(\"[dbo].[Account_Close]\", new { Id = 1 }); }\n    void B(Db c) { c.Execute(\"EXEC dbo.Account_Close @Id\"); }\n    void C(Db c) { c.Execute($\"[{schema}].[Account_Close]\"); }\n    void D(Db c) { c.Execute(\"Account_Close\"); }\n    void E(Log l) { l.Info(\"Account_Close was slow\"); l.Info(\"Refresh\"); l.Info(\"x.Account_Close\"); }\n    void F(Log l) { l.Info(\"Please call Refresh or delete from Account_Close later\"); }\n}\n",
            ),
            (
                "dao.py",
                "def close(cur, i):\n    cur.callproc(\"dbo.Account_Close\", [i])\n    cur.execute(\"CALL Account_Close(%s)\", [i])\n",
            ),
        ],
        checks: &[
            Has("Account_Close", "\"[dbo].[Account_Close]\"", "exact"),
            Has("Account_Close", "EXEC dbo.Account_Close @Id", "exact"),
            Has("Account_Close", "[{schema}].[Account_Close]", "exact"),
            Has("Account_Close", "c.Execute(\"Account_Close\")", "probable"),
            Has("Account_Close", "callproc", "exact"),
            Has("Account_Close", "CALL Account_Close(%s)", "exact"),
            Not("Account_Close", "l.Info", ""),
            Not("Refresh", "Info", ""),
        ],
    },
    Case {
        lang: "sql-tables-in-interpolated-and-verbatim-strings",
        files: &[
            ("schema.sql", "CREATE TABLE [dbo].[Orders] (Id INT);\nGO\n"),
            (
                "Repo.cs",
                "class Repo {\n    void A(Db c) { c.Execute($\"SELECT * FROM Orders WHERE Id = {F(\"x\")}\"); }\n    void B(Db c) { c.Execute(@\"SELECT TOP 0 * INTO #T\n        FROM [dbo].[Orders] -- verbatim\"); }\n    void C(Db c) { c.Execute(@\"\n        DELETE o\n        FROM [dbo].[Orders] o -- alias\n        INNER JOIN #T t ON t.Id = o.Id\"); }\n    void D(Log l) { l.Info($\"Orders {1} selected from Orders\"); }\n}\n",
            ),
            (
                "dao.py",
                "def f(cur, i):\n    cur.execute(f\"SELECT Id FROM Orders WHERE Id = {i}\")\n    cur.execute(\"DELETE FROM Orders\")\n",
            ),
        ],
        checks: &[
            Has("Orders", "$\"SELECT * FROM Orders", "exact"),
            Has("Orders", "-- verbatim", "exact"),
            Has("Orders", "-- alias", "exact"),
            Has("Orders", "f\"SELECT Id FROM Orders", "exact"),
            Has("Orders", "\"DELETE FROM Orders\"", "exact"),
            Not("Orders", "l.Info", ""),
        ],
    },
    Case {
        lang: "sql-column-of-a-table-in-its-statements",
        files: &[(
            "a.sql",
            "CREATE TABLE dbo.Orders (Id INT, Status INT);\nGO\nCREATE TABLE dbo.Items (Id INT, OrderId INT REFERENCES dbo.Orders (Id), Status INT);\nGO\nCREATE PROCEDURE dbo.P @Status INT AS\nBEGIN\n    SELECT o.Status FROM dbo.Orders o JOIN dbo.Items i ON i.OrderId = o.Id -- alias\n    SELECT i.Status FROM dbo.Orders o JOIN dbo.Items i ON i.OrderId = o.Id -- items\n    SELECT Status FROM dbo.Orders o JOIN dbo.Items i ON i.OrderId = o.Id -- either\n    UPDATE dbo.Orders SET Status = @Status -- alone\n    INSERT INTO dbo.Items (Id, Status) SELECT Id, 1 FROM dbo.Orders -- insert\n    SELECT COUNT(*) Status FROM dbo.Orders -- named\nEND\nGO\n",
        )],
        checks: &[
            Has("Orders.Status", "-- alias", "exact"),
            Has("Orders.Status", "-- alone", "exact"),
            Has("Orders.Status", "-- either", "probable"),
            Has("Orders.Status", "-- named", "probable"),
            Not("Orders.Status", "-- items", ""),
            Not("Orders.Status", "-- insert", ""),
            Has("Items.Status", "-- insert", "exact"),
        ],
    },
    Case {
        lang: "sql-names-that-only-look-like-uses",
        files: &[
            (
                "schema.sql",
                "CREATE TABLE orders (id INT, Status INT);\nCREATE TABLE users (id INT, Status INT);\nCREATE TABLE archive (id INT);\nCREATE PROCEDURE dbo.Refill AS BEGIN ALTER TABLE orders ADD Refill INT END\n",
            ),
            (
                "lite.sql",
                "CREATE TRIGGER [trg_items] AFTER UPDATE ON [items] BEGIN\n  UPDATE items SET n = (SELECT max(n) AS m FROM items);\nEND;\nINSERT INTO [other] VALUES (1);\n",
            ),
            (
                "q.sql",
                "SELECT id FROM orders WHERE id IN (SELECT id FROM @tmp WHERE Status = 1); -- variable\n",
            ),
            (
                "cte.sql",
                "WITH orders AS (SELECT Status FROM users) SELECT Status FROM orders; -- cte\n",
            ),
            (
                "A.java",
                "class Customer {\n    void orders() {}\n    void f(Db d) {\n        d.query(\"SELECT * FROM orders WHERE id = 1\");\n        log(\"select your items from orders\");\n        log(\"call archive\");\n    }\n}\n",
            ),
        ],
        checks: &[
            Has("orders", "SELECT * FROM orders WHERE", "exact"),
            Not("Customer.orders", "SELECT * FROM orders", "exact"),
            Not("orders", "your items", "exact"),
            Not("archive", "call archive", ""),
            Def("orders.Refill", "schema.sql:4"),
            Not("other", "INSERT INTO [other]", "trg_items"),
            Has("orders.Status", "-- variable", "probable"),
            Not("orders.Status", "-- cte", ""),
        ],
    },
    Case {
        lang: "sql-foreign-key-is-no-inheritance",
        files: &[
            (
                "A.cs",
                "public class User { public string Name; public void Save() {} }\npublic class Device { public string Name; public void Save() {} }\npublic class App {\n    User owner; // cs-field\n    void R(Device d) {\n        var a = d.Name; // cs-device\n        d.Save(); // cs-save-device\n    }\n    void S(User u) {\n        var b = u.Name; // cs-user\n        u.Save(); // cs-save-user\n    }\n}\n",
            ),
            (
                "t.sql",
                "CREATE TABLE [dbo].[User] ([Id] INT NOT NULL, [Name] VARCHAR(20));\nGO\nCREATE TABLE [dbo].[Device] (\n    [Id] INT IDENTITY(1,1) NOT NULL,\n    [Name] VARCHAR (20) NULL,\n    [CreationDate] DATETIME2 (7) NOT NULL,\n    CONSTRAINT [FK_Device_User] FOREIGN KEY ([UserId]) REFERENCES [dbo].[User] ([Id]) -- scanned\n);\nGO\n",
            ),
            (
                "u.sql",
                "CREATE TABLE Phone (Id INT, Name VARCHAR(20), UserId INT REFERENCES \"User\" (Id)); -- parsed\n",
            ),
        ],
        checks: &[
            Has("User.Name", "// cs-user", "exact"),
            Not("User.Name", "// cs-device", ""),
            Not("User.Save", "// cs-save-device", ""),
            NoOut("User.Name", "hierarchy"),
            NoOut("User.Name", "Device.Name"),
            Has("User", "// cs-field", "exact: field"),
            Has("User", "-- scanned", "exact: references"),
            Has("User", "-- parsed", "exact: references"),
            Out("User", "in `Phone`"),
            NoOut("User", "implements"),
            Def("Device", "type Device -> User"),
            Def("Phone", "type Phone -> User"),
        ],
    },
    Case {
        lang: "sql-prose-in-a-string-is-no-statement",
        files: &[(
            "Ui.cs",
            "public class Project { public int Id; }\npublic class Report { }\npublic class Ui {\n    void A(Db db) {\n        Show(\"Select a template (or create one) from Project\");\n        Show(\"Select a year, then a month from Report\");\n        Log(\"Delete entries from Project where expired\");\n        db.Query(\"SELECT p.Id FROM Project p WHERE p.Id = 1\");\n        db.Jpql(\"select p from Project p where p.Id = ?1\");\n    }\n}\n",
        )],
        checks: &[
            Not("Project", "Show(", ""),
            Not("Project", "Log(", ""),
            Not("Report", "Show(", ""),
            Has("Project", "db.Query", "exact"),
            Has("Project", "db.Jpql", "exact"),
        ],
    },
    Case {
        lang: "sql-prose-and-keys-beside-tables",
        files: &[
            (
                "Ui.cs",
                "public class Ui {\n    void A() {\n        Log(\"Select items, remove them from Orders!\");\n        Log(\"DELETE failed, cannot JOIN Orders\");\n        Log(\"SET up: see REFERENCES Orders\");\n        Tag(\"apiKey\");\n        Run(\"api_key_create\");\n        Run(\"Api_Key_Create\");\n        Run(\"exec api_key_create\");\n    }\n}\n",
            ),
            (
                "schema.sql",
                "CREATE TABLE Orders (Id int);\nCREATE TABLE ApiKey (Id int);\nGO\nCREATE PROCEDURE Api_Key_Create AS SELECT 1\nGO\n",
            ),
        ],
        checks: &[
            Not("Orders", "Log(", "exact"),
            Not("ApiKey", "Tag(", ""),
            Has("Api_Key_Create", "Run(\"Api_Key_Create\")", "probable"),
            Not("Api_Key_Create", "Run(\"api_key_create\")", ""),
            Has("Api_Key_Create", "Run(\"exec api_key_create\")", "probable"),
        ],
    },
    Case {
        lang: "sql-go-with-a-count-or-a-comment-ends-a-batch",
        files: &[(
            "a.sql",
            "CREATE PROCEDURE dbo.A1 @Id int\nAS\nSELECT 1 FROM dbo.X1\nGO -- end of A1\nCREATE TABLE dbo.X1 (Id int)\nGO 5\nINSERT INTO dbo.X1 VALUES (1) -- after\nGO /* done */\nCREATE PROCEDURE dbo.A2 AS SELECT 2\ngo\t2 -- twice\nEXEC dbo.A1 1 -- run\n",
        )],
        checks: &[
            Out("A1", "a.sql:1-3 "),
            Out("A2", "a.sql:9 "),
            Has("X1", "-- after", "exact"),
            Not("X1", "-- after", "A1"),
            Has("A1", "-- run", "exact"),
        ],
    },
    Case {
        lang: "sql-temp-table-is-defined-once",
        files: &[(
            "a.sql",
            "CREATE PROCEDURE dbo.A AS\nBEGIN\n  CREATE TABLE #Tmp (Id INT);\n  SELECT Id FROM #Tmp; -- read\n  SELECT Id FROM [#Tmp]; -- quoted\nEND\nGO\nCREATE TABLE dbo.X (Id INT);\nGO\n",
        )],
        checks: &[
            Out("a.sql", "# a.sql — 3 def(s)"),
            Out("a.sql", "type Tmp"),
            NoOut("a.sql", "type #Tmp"),
            Has("#Tmp", "-- read", "exact"),
            Has("Tmp", "-- read", "exact"),
            Has("#Tmp", "-- quoted", "exact"),
            Has("#Tmp.Id", "-- read", "exact"),
        ],
    },
    Case {
        lang: "sql-a-drop-or-an-alter-is-no-use",
        files: &[
            (
                "a.sql",
                "CREATE PROCEDURE dbo.Order_Close @Id INT AS\nUPDATE dbo.Orders SET Closed = 1 WHERE Id = @Id -- write\nGO\nCREATE TABLE dbo.Orders (Id INT, Closed BIT)\nGO\n",
            ),
            (
                "b.sql",
                "IF OBJECT_ID('dbo.Order_Close') IS NOT NULL -- guard-p\nBEGIN\n    DROP PROCEDURE [dbo].[Order_Close] -- drop-p\nEND\nGO\nCREATE PROCEDURE dbo.Order_Close @Id INT AS\nDELETE FROM dbo.Orders WHERE Id = @Id -- delete\nGO\nCREATE PROCEDURE dbo.Order_Run AS\nEXEC dbo.Order_Close 1 -- run\nGO\nIF OBJECT_ID(N'dbo.Orders') IS NOT NULL -- guard-t\nALTER TABLE dbo.Orders ADD Note INT -- alter-t\nGO\nTRUNCATE TABLE dbo.Orders -- truncate-t\nGO\nCREATE NONCLUSTERED INDEX [IX_Orders]\n    ON [dbo].[Orders] ([Id]) -- index-t\nGO\nDROP TABLE IF EXISTS dbo.Orders -- drop-t\nGO\nDROP TABLE IF EXISTS dbo.Orders; SELECT Id FROM dbo.Orders -- drop-and-read\nGO\nEXEC sp_rename 'dbo.Orders', 'Orders2' -- rename-t\nGO\n",
            ),
            (
                "z/A.cs",
                "public class A {\n    void B(Db db) {\n        db.Proc(\"[dbo].[Order_Close]\"); // cs-named\n        db.Exec(\"DROP TABLE dbo.Orders\"); // cs-drop\n        db.Exec(\"SELECT Id FROM dbo.Orders\"); // cs-read\n    }\n}\n",
            ),
        ],
        checks: &[
            Has("Order_Close", "-- run", "dbo (schema)"),
            Has("Order_Close", "// cs-named", "ref"),
            Has("Order_Close", "-- drop-p", "exact: drops"),
            Has("dbo.Order_Close", "-- drop-p", "exact: drops"),
            Not("dbo.Order_Close", "-- guard-p", ""),
            Def("Order_Close", "a.sql:1-"),
            Def("Order_Close", "b.sql:6-"),
            Has("Orders", "-- write", "exact: "),
            Has("Orders", "-- delete", "exact: "),
            Has("Orders", "// cs-read", "exact: ref"),
            Has("Orders", "// cs-drop", "exact: drops"),
            Has("Orders", "-- alter-t", "exact: alters"),
            Has("Orders", "-- index-t", "exact: alters"),
            Has("Orders", "-- truncate-t", "exact: truncates"),
            Has("Orders", "-- drop-t", "exact: drops"),
            Has("dbo.Orders", "-- drop-t", "exact: drops"),
            Not("dbo.Orders", "-- guard-t", ""),
            Not("dbo.Orders", "-- rename-t", ""),
        ],
    },
    Case {
        lang: "sql-postgres-drop-or-alter-is-no-use",
        files: &[(
            "a.sql",
            "CREATE TABLE orders (id int);\nDROP FUNCTION IF EXISTS close_order(integer); -- drop-f\nCREATE FUNCTION close_order(i integer) RETURNS void AS $$\nBEGIN\n  DELETE FROM orders WHERE id = i; -- delete\nEND;\n$$ LANGUAGE plpgsql;\nCREATE FUNCTION run_all() RETURNS void AS $$\nBEGIN\n  PERFORM close_order(1); -- run\nEND;\n$$ LANGUAGE plpgsql;\nALTER TABLE ONLY orders ADD COLUMN note text; -- alter-t\nCREATE INDEX CONCURRENTLY IF NOT EXISTS ix ON orders (id); -- index-t\nCREATE TRIGGER trg AFTER INSERT ON orders FOR EACH ROW EXECUTE FUNCTION close_order(); -- fires\nTRUNCATE TABLE orders; -- truncate-t\nSELECT id FROM orders; -- read\nDROP TABLE IF EXISTS orders CASCADE; -- drop-t\n",
        )],
        checks: &[
            Has("close_order", "-- run", "direct call"),
            Has("close_order", "-- fires", "direct call"),
            Has("close_order", "-- drop-f", "exact: drops"),
            Has("orders", "-- delete", "exact: ref"),
            Has("orders", "-- read", "exact: ref"),
            Has("orders", "-- alter-t", "exact: alters"),
            Has("orders", "-- index-t", "exact: alters"),
            Has("orders", "-- truncate-t", "exact: truncates"),
            Has("orders", "-- drop-t", "exact: drops"),
        ],
    },
    Case {
        lang: "sql-table-with-later-migrations",
        files: &[
            (
                "1.sql",
                "CREATE TABLE orders (id int, state text);\nCREATE TABLE a (id int);\nCREATE UNIQUE INDEX orders_state ON orders USING btree (state);\nSELECT 1 FROM a, orders WHERE rank_of(a.id) > 1; -- comma\n",
            ),
            (
                "2.sql",
                "ALTER TABLE orders\n    ADD COLUMN note text,\n    ADD total int DEFAULT 0 REFERENCES a ON DELETE CASCADE;\nALTER TABLE a ADD x int; -- other\n",
            ),
            (
                "3.sql",
                "ALTER TABLE `orders` ADD INDEX i (state), ADD kind int, CHANGE COLUMN state status text;\nCREATE PROCEDURE fix()\nBEGIN\n  IF 1 THEN\n    DELETE FROM orders;\n  END IF;\nEND;\nCREATE FUNCTION rank_of(a integer, b text) RETURNS bigint LANGUAGE sql AS $$ SELECT 1 $$;\n",
            ),
            (
                "Orders.cs",
                "class Orders { int Id; }\nclass Uses { Orders all; }\n",
            ),
        ],
        checks: &[
            Def("orders", "1.sql:1"),
            Def("orders", "2.sql:1-3"),
            Def("orders", "ADD COLUMN note text, ADD total int"),
            Def("orders.note", "2.sql:2"),
            Def("orders.total", "2.sql:3"),
            Def("orders.kind", "3.sql:1"),
            Has("orders", "-- comma", "exact: ref"),
            Has("rank_of", "-- comma", "direct call"),
            Def("fix", "3.sql:2-7"),
            Def("rank_of", "3.sql:8"),
            NoOut("orders.i", "3.sql"),
            NoOut("orders.CHANGE", "3.sql"),
            NoOut("orders_state", "btree()"),
            // The class of that name keeps its members and its uses.
            Def("Orders", "Orders.cs:1"),
            Has("Orders", "class Uses", "field"),
        ],
    },
    Case {
        lang: "sql-tsql-functions-need-a-schema",
        files: &[(
            "a.sql",
            "-- see `Total`\nCREATE FUNCTION dbo.Total (@Id int) RETURNS int AS BEGIN RETURN 1 END\nGO\nCREATE PROCEDURE dbo.P @Id int AS\nBEGIN\n  ALTER TABLE dbo.T ADD a int, b varchar(10)\n  RAISERROR('x', 1, 1)\n  UPDATE dbo.T SET a = dbo.Total(@Id) WHERE CHAR(1) = '1' -- own\nEND\nGO\n",
        )],
        checks: &[
            Has("Total", "-- own", "exact: dbo (schema)"),
            Def("T.a", "a.sql:6"),
            Def("T.b", "a.sql:6 "),
            NoOut("P", "RAISERROR()"),
            NoOut("P", "CHAR()"),
        ],
    },
    Case {
        lang: "sql-like-and-a-trigger-without-parameters",
        files: &[(
            "a.sql",
            "CREATE TABLE orders (id int);\nCREATE TABLE copy1 (LIKE orders INCLUDING ALL);\nCREATE TABLE copy2 LIKE orders;\nSELECT 1 FROM z WHERE q LIKE orders; -- pattern\nCREATE TRIGGER tr AFTER INSERT ON orders FOR EACH ROW EXECUTE FUNCTION f();\n",
        )],
        checks: &[
            Has("orders", "copy1", "exact: ref"),
            Has("orders", "copy2", "exact: ref"),
            Not("orders", "-- pattern", ""),
            Has("orders", "CREATE TRIGGER", "exact: ref"),
            NoOut("orders", "exact: param"),
        ],
    },
    Case {
        lang: "csharp-namespace-of-a-misread-file",
        files: &[
            (
                "Core.cs",
                "namespace Shop.Core\n{\n    public class Repo { public void Load() { } }\n    public class Tail\n    {\n        public void Work(int a)\n        {\n#if NET\n            if (a > 1) {\n#else\n            if (a > 2) {\n#endif\n                a++;\n            }\n        }\n    }\n}\n",
            ),
            (
                "Other.cs",
                "namespace Shop.Other\n{\n    public class Repo { public void Load() { } }\n}\n",
            ),
            (
                "Use.cs",
                "using Shop.Core;\nnamespace App { class U { void Go() { var r = new Repo(); r.Load(); /* core */ } } }\n",
            ),
            (
                "Use2.cs",
                "using Shop.Other;\nnamespace App { class U2 { void Go() { var r = new Repo(); r.Load(); /* other */ } } }\n",
            ),
        ],
        checks: &[
            Has("Shop.Core.Repo.Load", "/* core */", "exact"),
            Not("Shop.Core.Repo.Load", "/* other */", ""),
            NoOut("Shop.Core.Repo.Load", "Other.cs"),
        ],
    },
    Case {
        lang: "sql-statements-of-each-dialect",
        files: &[
            (
                "my.sql",
                "CREATE TABLE users (id int, key text, period int, KEY ix (id));\nALTER TABLE users DROP INDEX ix, ADD COLUMN email text;\nALTER TABLE users ADD (phone int, fax int);\nUPDATE users u JOIN roles r ON u.id = r.id SET u.id = 1; -- join\nUPDATE roles r, users u SET u.id = 1; -- list\nSELECT 1 FROM (roles CROSS JOIN users); -- nested\nSELECT 1 FROM (roles, users); -- nested list\nSELECT 1 WHERE total(@x) > 1; -- host\nTRUNCATE users;\nGRANT CREATE TABLE TO bob;\nCREATE TABLE commit (id int);\nCREATE TABLE big AS\nSELECT id\nFROM users;\n",
            ),
            (
                "ora.sql",
                "CREATE FUNCTION total(ids int[], b timestamp WITH time zone) RETURNS TABLE (a int) AS $$ SELECT 1 $$;\nCREATE PROCEDURE pay(id IN NUMBER) IS\n  n NUMBER;\nBEGIN\n  UPDATE users SET id = 1; -- pay\nEND;\nCREATE TABLE after_pay (id int);\n",
            ),
            (
                "t.ddl",
                "ALTER TABLE users ADD DEFAULT 0 FOR id;\nCREATE TABLE open_one (\nCREATE TABLE next_one (id int);\n",
            ),
        ],
        checks: &[
            Def("users.key", "my.sql:1"),
            Def("users.period", "my.sql:1"),
            NoOut("users.ix", "KEY ix"),
            Def("users.email", "my.sql:2"),
            Def("users.phone", "my.sql:3"),
            Def("users.fax", "my.sql:3"),
            Has("users", "-- join", "exact: ref"),
            Has("users", "-- list", "exact: ref"),
            Has("users", "-- nested", "exact: ref"),
            Has("users", "-- nested list", "exact: ref"),
            Has("users", "TRUNCATE users", "truncates"),
            Has("total", "-- host", "exact: direct call"),
            NoOut("bob", "type"),
            Def("commit", "my.sql:11"),
            Def("big", "my.sql:12-14"),
            Has("users", "FROM users;", "exact: ref"),
            Out(
                "total",
                "total(ids int[], b timestamp WITH time zone) RETURNS TABLE (a int)`",
            ),
            Def("pay", "ora.sql:2-6"),
            Out("pay", "pay(id IN NUMBER)`"),
            Out("users", "ora.sql:5 in `pay`"),
            Def("after_pay", "ora.sql:7"),
            Def("users", "t.ddl:1"),
            NoOut("users.DEFAULT", "t.ddl"),
            Def("next_one", "t.ddl:3"),
        ],
    },
    Case {
        lang: "line-java",
        files: &[(
            "A.java",
            r#"class Err { Err(String m) {} Err go() { return this; } }
class A {
  Object g(Object o) { return o; }
  void f() {
    Object x = // wrong
      new Err("x"); // right
    g( // wrong
      new Err("z")); // right
    new Err("y") // right
      .go(); // wrong
  }
}
"#,
        )],
        checks: &[
            NoOut("Err", "A.java:5"),
            NoOut("Err", "A.java:7"),
            NoOut("Err", "A.java:10"),
            Out("Err", "A.java:6 in"),
            Out("Err", "A.java:8 in"),
            Out("Err", "A.java:9 in"),
        ],
    },
    Case {
        lang: "line-cs",
        files: &[(
            "A.cs",
            r#"class Err { public Err(string m) {} }
class A {
  object G(object o) => o;
  object F() {
    return G( // wrong
      new Err("x")); // right
  }
}
"#,
        )],
        checks: &[NoOut("Err", "A.cs:5"), Out("Err", "A.cs:6 in")],
    },
    Case {
        lang: "line-ts",
        files: &[(
            "a.ts",
            r#"class Err { constructor(m: string) {} go() { return this; } }
function g(o: any) { return o; }
function f() {
  const x = // wrong
    new Err("x"); // right
  new Err("y") // right
    .go(); // wrong
  return g( // wrong
    new Err("z")); // right
}
"#,
        )],
        checks: &[
            NoOut("Err", "a.ts:4"),
            NoOut("Err", "a.ts:7"),
            NoOut("Err", "a.ts:8"),
            Out("Err", "a.ts:5 in"),
            Out("Err", "a.ts:6 in"),
            Out("Err", "a.ts:9 in"),
        ],
    },
    Case {
        lang: "line-kotlin",
        files: &[(
            "A.kt",
            r#"class Err(val m: String) { fun go() = this }
fun g(o: Any) = o
fun f(): Any {
  val x = // wrong
    Err("x") // right
  Err("y") // right
    .go() // wrong
  return g( // wrong
    Err("z")) // right
}
"#,
        )],
        checks: &[
            NoOut("Err", "A.kt:4"),
            NoOut("Err", "A.kt:7"),
            NoOut("Err", "A.kt:8"),
            Out("Err", "A.kt:5 in"),
            Out("Err", "A.kt:6 in"),
            Out("Err", "A.kt:9 in"),
        ],
    },
    Case {
        lang: "line-rust",
        files: &[(
            "src/a.rs",
            r#"pub struct Err { m: i32 }
impl Err { fn go(&self) {} }
fn g(e: i32, o: Err) {}
fn f() {
    let x = // wrong
        Err { m: 1 }; // right
    Err { m: 2 } // right
        .go(); // wrong
    g( // wrong
        1,
        Err { m: 3 }, // right
    );
}
"#,
        )],
        checks: &[
            NoOut("Err", "src/a.rs:5"),
            NoOut("Err", "src/a.rs:8"),
            NoOut("Err", "src/a.rs:9"),
            Out("Err", "src/a.rs:6 in"),
            Out("Err", "src/a.rs:7 in"),
            Out("Err", "src/a.rs:11 in"),
        ],
    },
    Case {
        lang: "line-go",
        files: &[(
            "a.go",
            r#"package a

type Group struct{ X int }

func many(a int, g []Group) {}
func one(g Group)          {}
func f() {
	many( // wrong
		1,
		[]Group{ // right
			{X: 1},
		},
	)
	one( // wrong
		Group{X: 1}, // right
	)
}
"#,
        )],
        checks: &[
            NoOut("Group", "a.go:8"),
            NoOut("Group", "a.go:14"),
            Out("Group", "a.go:10 in"),
            Out("Group", "a.go:15 in"),
        ],
    },
    Case {
        lang: "line-scala",
        files: &[(
            "A.scala",
            r#"class Err(m: String)
object P {
  def f(): Any =
    Left( // wrong
      new Err("x") // right
    )
}
"#,
        )],
        checks: &[NoOut("Err", "A.scala:4"), Out("Err", "A.scala:5 in")],
    },
    Case {
        lang: "ignored-name",
        files: &[
            (
                "Cmd.scala",
                r#"package a
abstract class Cmd { def run(o: Int): Unit }
abstract class CmdHelp extends Cmd
"#,
            ),
            (
                "Default.scala",
                r#"package a
class Default extends CmdHelp {
  override def run(o: Int): Unit = println(o)
}
"#,
            ),
            (
                "Jobs.java",
                r#"class Job { void go() {} }
class Slow extends Job { }
class Task extends Slow { void go() {} }
class Night extends Task { void go() {} }
"#,
            ),
        ],
        checks: &[Def("Cmd.run", "[Default]"), Def("Job.go", "[Task]")],
    },
    Case {
        lang: "scala-default-value",
        files: &[(
            "Settings.scala",
            r#"trait Settings { def load(): Int = 1 }
class Up(size: Int = Conf.limit(2)) extends Settings {
  def go(max: Int = load())(min: Int = Conf.limit(1)) = max
}
object Conf { def limit(n: Int): Int = n }
"#,
        )],
        checks: &[
            Has("Settings.load", "load())", "hierarchy"),
            Has("Conf.limit", "Conf.limit(1)", "exact"),
            Has("Conf.limit", "Conf.limit(2)", "exact"),
        ],
    },
    Case {
        lang: "go-empty-interface",
        files: &[(
            "a.go",
            r#"package a

func plain(x interface{}) {}
func some(x interface{ Close() error }) {}
"#,
        )],
        checks: &[
            NoOut("a.go", "type interface{}"),
            Out("a.go", "type interface{ Close() error }"),
        ],
    },
    Case {
        lang: "ruby-builtin-name",
        files: &[(
            "topic.rb",
            r#"class Topic
  def merge!(story)
  end
  def absorb!(story)
  end
end
def run(query, topic)
  query.merge!(a: 1) # lib
  topic.absorb!(2) # own
end
"#,
        )],
        checks: &[
            Not("Topic.merge!", "# lib", ""),
            Out("Topic.merge!", "topic.rb:8"),
            Has("Topic.absorb!", "# own", "probable"),
        ],
    },
];

fn defs_section(out: &str) -> &str {
    let Some(start) = out.find("## Defs") else {
        return "";
    };
    let rest = &out[start..];
    let end = rest[1..].find("\n## ").map_or(rest.len(), |i| i + 1);
    &rest[..end]
}

static NEXT_ID: AtomicUsize = AtomicUsize::new(0);

/// The group a case runs in: its `lang` up to the second `-` when that is a group (`csharp-spec`),
/// else up to the first (`go`), else `other`; so every case runs in exactly one group.
fn group(lang: &str) -> &'static str {
    let mut parts = lang.split('-');
    let one = parts.next().unwrap_or(lang);
    let two = parts.next().map(|b| format!("{one}-{b}"));
    let pick = |n: &str| GROUPS.iter().copied().find(|g| *g == n);
    two.as_deref()
        .and_then(pick)
        .or_else(|| pick(one))
        .unwrap_or(OTHER)
}

const OTHER: &str = "other";

/// One `#[test]` per group so the harness runs them on all cores; `matrix_other` takes every
/// case whose `lang` names no group.
macro_rules! matrix_groups {
    ($($test:ident => $group:literal,)*) => {
        const GROUPS: &[&str] = &[$($group),*];
        $(#[test] fn $test() { run_group($group); })*
        #[test]
        fn matrix_other() {
            run_group(OTHER);
        }
    };
}

matrix_groups! {
    matrix_csharp_spec => "csharp-spec",
    matrix_csharp => "csharp",
    matrix_go_spec => "go-spec",
    matrix_go_rules => "go-rules",
    matrix_go => "go",
    matrix_cpp_rules => "cpp-rules",
    matrix_cpp => "cpp",
    matrix_java => "java",
    matrix_dart => "dart",
    matrix_rust => "rust",
    matrix_ts => "ts",
    matrix_typescript => "typescript",
    matrix_python => "python",
    matrix_vb => "vb",
    matrix_pascal => "pascal",
    matrix_swift => "swift",
    matrix_scala => "scala",
    matrix_ruby => "ruby",
    matrix_php => "php",
    matrix_kotlin => "kotlin",
}

/// Runs a group's cases on a few threads: one long group (`rust`) would set the suite's time.
fn run_group(name: &str) {
    let cases: Vec<&Case> = (CASES.iter().chain(HIERARCHY).chain(GAPS))
        .filter(|c| group(c.lang) == name)
        .collect();
    assert!(!cases.is_empty(), "matrix group {name} has no cases");
    let next = AtomicUsize::new(0);
    let worker = || {
        let mut out = Vec::new();
        loop {
            let i = next.fetch_add(1, Ordering::Relaxed);
            let Some(case) = cases.get(i) else {
                return out;
            };
            out.push((i, run_case(case)));
        }
    };
    let mut results: Vec<(usize, Vec<String>)> = std::thread::scope(|s| {
        let workers: Vec<_> = (0..4).map(|_| s.spawn(worker)).collect();
        (workers.into_iter())
            .flat_map(|w| w.join().expect("matrix worker"))
            .collect()
    });
    results.sort_by_key(|r| r.0);
    assert_eq!(results.len(), cases.len());
    let failures: Vec<String> = results.into_iter().flat_map(|r| r.1).collect();
    assert!(
        failures.is_empty(),
        "{} matrix failure(s):\n\n{}",
        failures.len(),
        failures.join("\n")
    );
}

/// The failed checks of one case.
fn run_case(case: &Case) -> Vec<String> {
    let mut failures = Vec::new();
    let dir: PathBuf = std::env::temp_dir().join(format!(
        "haluz_matrix_{}_{}_{}",
        case.lang,
        std::process::id(),
        NEXT_ID.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = fs::remove_dir_all(&dir);
    for (rel, content) in case.files {
        let full = dir.join(rel);
        fs::create_dir_all(full.parent().expect("fixture parent")).expect("create dir");
        fs::write(full, content).expect("write fixture");
    }
    for check in case.checks {
        let (query, ok, what) = match check {
            Has(q, snip, tag) | Not(q, snip, tag) => {
                let (out, uses) = run(&dir, q, false);
                let hit = (uses.iter()).any(|(row, s, _)| s.contains(snip) && row.contains(tag));
                let want = matches!(check, Has(..));
                let verb = if want { "missing" } else { "unexpected" };
                (q, hit == want, (format!("{verb} `{snip}` [{tag}]"), out))
            }
            InTests(q, snip) => {
                let (out, uses) = run(&dir, q, false);
                let ok = (uses.iter()).any(|(_, s, test)| *test && s.contains(snip));
                (q, ok, (format!("`{snip}` not listed as a test"), out))
            }
            Def(q, text) => {
                // With source: a locations-only outline names a callable without its signature.
                let (out, _) = run(&dir, q, true);
                let ok = defs_section(&out).contains(text);
                (q, ok, (format!("def `{text}` missing"), out))
            }
            Out(q, text) | NoOut(q, text) => {
                let (out, uses) = run(&dir, q, false);
                // Every use's snippet too: the text answer leaves out those of exact rows.
                let seen = out.contains(text) || uses.iter().any(|(_, s, _)| s.contains(text));
                let want = matches!(check, Out(..));
                let verb = if want { "missing" } else { "unexpected" };
                (q, seen == want, (format!("{verb} `{text}`"), out))
            }
        };
        if !ok {
            failures.push(format!(
                "[{}] `{query}`: {}\n{}",
                case.lang,
                what.0,
                indent(&what.1)
            ));
        }
    }
    let _ = fs::remove_dir_all(&dir);
    failures
}

/// The answer (locations only unless `include_source`) and its listed uses as (row, snippet, is
/// a test) from the result itself: the text keeps a snippet only under rows the reader has to
/// judge.
fn run(
    dir: &std::path::Path,
    query: &str,
    include_source: bool,
) -> (String, Vec<(String, String, bool)>) {
    let res = explore_structured(&ExploreRequest {
        query: query.to_string(),
        path: dir.to_path_buf(),
        max_results: 50,
        include_source,
    });
    match res {
        Ok(r) => {
            let uses = (r.calls.iter().map(|c| (c, false)))
                .chain(r.test_calls.iter().map(|c| (c, true)))
                .map(|(c, test)| (c.row(), c.snippet.clone(), test))
                .collect();
            (r.format_text(), uses)
        }
        Err(e) => (format!("error: {e}"), Vec::new()),
    }
}

fn indent(out: &str) -> String {
    out.lines()
        .filter(|l| !l.is_empty() && !l.starts_with("> "))
        .take(25)
        .map(|l| format!("    | {l}"))
        .collect::<Vec<_>>()
        .join("\n")
}

#[test]
fn test_and_example_paths_are_classified_per_language_convention() {
    use haluz::search::is_non_prod_path;
    use std::path::Path;
    let non_prod = [
        "tests/integration.rs",
        "benches/speed.rs",
        "examples/demo.rs",
        "src/test/java/app/StorageTest.java",
        "app/src/test/kotlin/StorageTest.kt",
        "src/Storage.Tests/StorageTests.cs",
        "MyApp.UnitTests/StorageTests.cs",
        "pkg/storage_test.go",
        "test_storage.py",
        "pkg/tests/test_storage.py",
        "spec/storage_spec.rb",
        "test/storage_test.exs",
        "src/__tests__/storage.js",
        "src/storage.test.ts",
        "src/storage.spec.ts",
        "cypress/e2e/login.cy.js",
        "Tests/AppTests/StorageTests.swift",
        "test/storage_test.dart",
        "tests/Unit/StorageTest.php",
        "internal/testutil/fake.go",
        "benchmarks/run.py",
    ];
    let prod = [
        "src/storage.rs",
        "src/testimonials/card.tsx",
        "src/components/TestimonialCard.tsx",
        "src/latest/feed.ts",
        "src/contest/rules.py",
        "src/attestation.go",
        "lib/testament.rb",
        "src/Manifest.java",
        "app/protest_handler.py",
    ];
    let wrong: Vec<String> = non_prod
        .iter()
        .filter(|p| !is_non_prod_path(Path::new(p)))
        .map(|p| format!("should be test/example: {p}"))
        .chain(
            prod.iter()
                .filter(|p| is_non_prod_path(Path::new(p)))
                .map(|p| format!("should be production: {p}")),
        )
        .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
