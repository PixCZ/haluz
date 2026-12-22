#[path = "../../../../hit.rs"]
mod hit;

pub use b4core as inner;
pub use b4core::Engine;

pub mod alt {
    pub struct Engine;
    impl Engine {
        pub fn start(&self) { crate::hit::hit("Engine.start#alt") }
    }
}

#[macro_export]
macro_rules! save_it {
    ($x:expr) => {
        $x.save()
    };
}
