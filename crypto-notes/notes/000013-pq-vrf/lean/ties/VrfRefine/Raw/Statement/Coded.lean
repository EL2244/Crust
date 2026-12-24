import VrfRefine.Raw.Statement.Cells
/-! # The games played by code at each function on strings -/
noncomputable section
namespace VrfRefine.Raw
open Classical Common Vrf.Core
variable {S : Type} {B : S → Type}

/-- M f u says that u is the mean of f over the functions G of E. -/
def Averages (M : (((s : S) → B s) → ℝ) → ℝ → Prop) (E : Env S B) : Prop :=
  (∀ p, M (fun G => (Env.fixed G).Pr p) (E.Pr p)) ∧ ∀ f f' u u', M f u → M f' u' → M (fun G => f G - f' G) (u - u')
def MeanAverages : Prop := ∀ (S : Type) (B : S → Type) [∀ s, Countable (B s)] (β : (s : S) → PMF (B s)), Averages (Mean β) (.random β)
/-- A claim on all exact bridges and means. -/
def AllMeans (P : ∀ {S Q : Type} {B : S → Type} {R : Q → Type}, Bridge B R → ((((s : S) → B s) → ℝ) → ℝ → Prop) → Env Q R → Prop) : Prop :=
  AllExact fun b E F => ∀ M, Averages M E → P b M F

/-! ## Other code for the calls of T, and when it has their laws in E -/
structure SchemeCode (T : Scheme S B) where
  (keygen : Prog S B (T.PK × T.SK)) (eval : T.PK → T.SK → T.In → Prog S B (Option T.Out))
  (prove : T.PK → T.SK → T.In → T.Aux → Prog S B ((Option T.Proof × T.Leak) × T.SK)) (verify : T.PK → T.In → T.Proof → Prog S B (Option T.Out))
abbrev SchemeCode.scheme {T : Scheme S B} (c : SchemeCode T) := T.recode c.keygen c.eval c.prove c.verify
def SchemeCode.Fits {T : Scheme S B} (c : SchemeCode T) (E : Env S B) : Prop := Agree E T.keygen c.keygen ∧
  (∀ k s x, Agree E (T.eval k s x) (c.eval k s x)) ∧ (∀ k s x a, Agree E (T.prove k s x a) (c.prove k s x a)) ∧
  ∀ k x π, Agree E (T.verify k x π) (c.verify k x π)
structure TagCode (T : Tag S B) where
  (keygen : Prog S B (T.PK × T.SK)) (eval : T.PK → T.SK → T.In → Prog S B (Option T.Out)) (request : T.PK → Prog S B (T.Req × T.Wait))
  (reply : T.SK → T.Req → Prog S B ((Option (T.Rep × T.Link) × T.Leak) × T.SK)) (check : T.Wait → T.Rep → Prog S B (Option T.VK × T.Told))
  (prove : T.SK → T.Link → T.In → T.Aux → Prog S B ((Option T.Proof × T.Leak) × T.SK × T.Link))
  (verify : T.VK → T.In → T.Proof → Prog S B ((Option T.Out × T.Told) × Option T.VK))
abbrev TagCode.tag {T : Tag S B} (c : TagCode T) := T.recode c.keygen c.eval c.request c.reply c.check c.prove c.verify
def TagCode.Fits {T : Tag S B} (c : TagCode T) (E : Env S B) : Prop := Agree E T.keygen c.keygen ∧
  (∀ k s x, Agree E (T.eval k s x) (c.eval k s x)) ∧ (∀ k, Agree E (T.request k) (c.request k)) ∧
  (∀ s z, Agree E (T.reply s z) (c.reply s z)) ∧ (∀ w z, Agree E (T.check w z) (c.check w z)) ∧
  (∀ s l x a, Agree E (T.prove s l x a) (c.prove s l x a)) ∧ ∀ k x π, Agree E (T.verify k x π) (c.verify k x π)
structure RingCode (T : Ring S B) where
  (keygen : Prog S B (T.PK × T.SK)) (eval : T.SK → T.In → Prog S B (Option T.Out))
  (prove : T.SK → List T.PK → T.In → T.Msg → T.Aux → Prog S B (Option T.Proof × T.Leak))
  (verify : List T.PK → T.In → T.Msg → T.Proof → Prog S B (Option T.Out))
abbrev RingCode.ring {T : Ring S B} (c : RingCode T) := T.recode c.keygen c.eval c.prove c.verify
def RingCode.Fits {T : Ring S B} (c : RingCode T) (E : Env S B) : Prop := Agree E T.keygen c.keygen ∧
  (∀ s x, Agree E (T.eval s x) (c.eval s x)) ∧ (∀ s l x m a, Agree E (T.prove s l x m a) (c.prove s l x m a)) ∧
  ∀ l x m π, Agree E (T.verify l x m π) (c.verify l x m π)

/-- **Code in place of a verifier.** At each G the code v G has the law of the model's verifier that reads G through the bridge. -/
def CodedVerifiers : Prop := AllMeans fun {S Q B R} b M F => ∀ (T : Verifier Q R)
  (v : ((s : S) → B s) → T.PK → T.In → T.Proof → Prog S B (Option T.Out)), let T' := T.via b.read
  (∀ G k x π, Agree (.fixed G) (T'.verify k x π) (v G k x π)) → let C G := T'.recode (v G)
  (∀ (plain : ∀ x, NoDraw (b.read x)) t A, M (fun G => (C G).wrong (.fixed G) (truth plain t) A) (T.wrong F t (b.layer.run A))) ∧
  (∀ A, M (fun G => (C G).forks (.fixed G) A) (T.forks F (b.layer.run A))) ∧
  (∀ A, M (fun G => (C G).collides (.fixed G) A) (T.collides F (b.layer.run A))) ∧
  (∀ W A, M (fun G => (C G).hits (.fixed G) W A) (T.hits F W (b.layer.run A))) ∧
  (∀ w A, M (fun G => (C G).displays (.fixed G) w A) (T.displays F w (b.layer.run A))) ∧
  (∀ m N χ w (A : T'.Owner m N), M (fun G => (C G).steers (.fixed G) χ w A) (T.steers F χ w (b.turn A)) ∧
    ∀ μ, M (fun G => (C G).allowed (.fixed G) χ w A μ) (T.allowed F χ w (b.turn A) μ)) ∧
  ∀ (Y : Type) (list : T.Out → Finset Y), (∀ A, M (fun G => (C G).splits (.fixed G) list A) (T.splits F list (b.layer.run A))) ∧
    ∀ (plain : ∀ x, NoDraw (b.read x)) (u : T.Menu Y) A, let u' := menu plain u
      M (fun G => (C G).escapes (.fixed G) list ⟨u'.at', u'.plain⟩ A) (T.escapes F list u (b.layer.run A))
/-- The games on the secrets of a system, where the code C G has the types of T. -/
def Secrets {Q : Type} {R : Q → Type} (b : Bridge B R) (M : (((s : S) → B s) → ℝ) → ℝ → Prop) (F : Env Q R) (T : System Q R)
    (real : ((s : S) → B s) → (system b.read T).Player Prop → ℝ)
    (test : ((s : S) → B s) → (T.Entry → PMF T.Out) → (system b.read T).Tester → ℝ)
    (guess : ((s : S) → B s) → ℕ → (system b.read T).Player (List (T.Entry × T.Out)) → ℝ) : Prop :=
  (∀ A, M (real · A) (T.real F (b.turn A))) ∧ (∀ μ A, M (test · μ A) (T.pseudorandom F μ (b.turn A))) ∧
  ∀ n A, M (guess · n A) (T.chance F (T.predicts n) (b.turn A))
/-- **Code in place of a scheme.** -/
def CodedSchemes : Prop := AllMeans fun {_ Q _ R} b M F => ∀ (T : Scheme Q R) (c : _ → SchemeCode (T.via b.read)),
  (∀ G, (c G).Fits (.fixed G)) → let C G := (c G).scheme
  (∀ x a, M (fun G => (C G).gapAt (.fixed G) x a) (T.gapAt F x a)) ∧ ∀ U : T.Users, let P := T.system U; let P' G := (C G).system U
    Secrets b M F P (fun G => (P' G).real (.fixed G)) (fun G => (P' G).pseudorandom (.fixed G))
      (fun G n => (P' G).chance (.fixed G) ((P' G).predicts n)) ∧
    (∀ due A, M (fun G => (P' G).chance (.fixed G) (Scheme.gaps (S := C G) U due) A) (P.chance F (Scheme.gaps U due) (b.turn A))) ∧
    (∀ A, M (fun G => (P' G).chance (.fixed G) (Scheme.errs (S := C G) U) A) (P.chance F (Scheme.errs U) (b.turn A))) ∧
    (∀ A, M (fun G => (P' G).chance (.fixed G) (Scheme.lies (S := C G) U) A) (P.chance F (Scheme.lies U) (b.turn A))) ∧
    ∀ A, M (fun G => (P' G).chance (.fixed G) (Scheme.mauls (S := C G) U) A) (P.chance F (Scheme.mauls U) (b.turn A))
/-- **Code in place of a tag.** -/
def CodedTags : Prop := AllMeans fun {_ Q _ R} b M F => ∀ (T : Tag Q R) (c : _ → TagCode (tag b.read T)),
  (∀ G, (c G).Fits (.fixed G)) → let C G := (c G).tag
  (∀ xs, M (fun G => (C G).gapAt (.fixed G) xs) (T.gapAt F xs)) ∧ (∀ A, M (fun G => (C G).forks (.fixed G) A) (T.forks F (b.turn A))) ∧
  (∀ (plain : ∀ x, NoDraw (b.read x)) t A, M (fun G => (C G).wrong (.fixed G) (truth plain t) A) (T.wrong F t (b.turn A))) ∧
  (∀ W A, M (fun G => (C G).hits (.fixed G) W A) (T.hits F W (b.turn A))) ∧ ∀ n y, let P' G := (C G).system n y
    Secrets b M F (T.system n y) (fun G => (P' G).real (.fixed G)) (fun G => (P' G).pseudorandom (.fixed G))
      fun G n => (P' G).chance (.fixed G) ((P' G).predicts n)
/-- **Code in place of a ring scheme.** -/
def CodedRings : Prop := AllMeans fun {_ Q _ R} b M F => ∀ (T : Ring Q R) (c : _ → RingCode (ring b.read T)),
  (∀ G, (c G).Fits (.fixed G)) → let C G := (c G).ring
  (∀ (plain : ∀ x, NoDraw (b.read x)) t A, M (fun G => (C G).wrong (.fixed G) (truth plain t) A) (T.wrong F t (b.layer.run A))) ∧
  (∀ A, M (fun G => (C G).exceeds (.fixed G) A) (T.exceeds F (b.layer.run A))) ∧
  (∀ W A, M (fun G => (C G).hits (.fixed G) W A) (T.hits F W (b.layer.run A))) ∧ ∀ n y, let P := T.system n y; let P' G := (C G).system n y
    Secrets b M F P (fun G => (P' G).real (.fixed G)) (fun G => (P' G).pseudorandom (.fixed G))
      (fun G n => (P' G).chance (.fixed G) ((P' G).predicts n)) ∧
    (∀ A, M (fun G => (P' G).chance (.fixed G) (C G).gaps A) (P.chance F T.gaps (b.turn A))) ∧
    (∀ A, M (fun G => (P' G).chance (.fixed G) (C G).forges A) (P.chance F T.forges (b.turn A))) ∧
    ∀ A, M (fun G => (P' G).chance (.fixed G) (C G).frames A) (P.chance F T.frames (b.turn A))
end VrfRefine.Raw
