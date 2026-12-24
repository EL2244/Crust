import ThreeXors.KinderWorld.Statements
import ThreeXors.KinderWorld.FromLpn
import BeyondAlekhnovich.UniformNoise.Hides

/-! # Under LPN the world is kind

This test of the definitions starts from the main theorem of note 000053 on LPN, `border_noise_hides`. Nothing else in the project
depends on it. -/

namespace ThreeXors.KinderWorld

theorem kind_under_lpn : KindUnderLPN := fun δ pos lpn =>
  have hide : UniformProductsHide := BeyondAlekhnovich.border_noise_hides δ pos lpn
  ⟨pads_of_uniform_products hide, labels_of_uniform_products hide⟩

end ThreeXors.KinderWorld
