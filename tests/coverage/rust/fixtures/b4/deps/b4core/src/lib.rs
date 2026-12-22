#[path = "../../../../hit.rs"]
mod hit;
use hit::hit;

pub struct Engine;
impl Engine {
    pub fn start(&self) { hit("Engine.start#core") }
}
pub struct Repo;
impl Repo {
    pub fn save(&self) { hit("Repo.save#core") }
}
