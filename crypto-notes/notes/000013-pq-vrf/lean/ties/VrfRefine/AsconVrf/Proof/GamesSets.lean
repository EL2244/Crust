import VrfRefine.AsconVrf.Statement.Sets
import VrfRefine.AsconVrf.Proof.GamesFits
/-! # One function for the three parameter sets -/
noncomputable section
namespace VrfRefine.AsconVrf
open Classical Aeneas Aeneas.Std Vrf Vrf.Core Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded Vrf.Symmetric.AsconVrf
open Common hiding beside right

section
variable {G Z W K P Y Q' : Type} {RG : G → Type} {V : Z → Type} {R' : Q' → Type} {F : Frame RG V W K} {rel}
  {Γ : Nizk.System rel V P K} (C : Writing (F.scheme Γ Y) R') (n : ∀ z, NoDraw (C.layer z)) (H : (y : Q') → R' y)
theorem written_eval (pk k x) : val H (C.scheme.eval pk k x) = some (C.str (val H (C.layer (.inr ((C.key pk, x),
    F.fn k (val (fun z => val H (C.layer (.inl (.inl z)))) (F.point (C.key pk) x))))))) := by
  simp only [outer, Core.left, Core.right, val_map, val_via, val_bind, val_call, val_pure, Option.elim_some, Option.map_some]
include n
theorem written_keygen : fixed H C.scheme.keygen = (fixed (fun z => val H (C.layer (.inl z))) F.keygen).map (Prod.map C.put id) := by
  rw [Vole.fixed_map, Vrf.Math.fixed_via H _ _ fun z => fixed_eq_val H (n z), Vrf.Math.fixed_left]
theorem written_truth (pk x) : val H ((C.truth (F.truth.hashed Y)).at' pk x) = (val (fun z => val H (C.layer (.inl z)))
    (F.truth.at' (C.key pk) x)).map fun v => C.str (val H (C.layer (.inr ((C.key pk, x), v)))) := by
  simp only [Writing.truth, if_pos n, Truth.hashed, outer, Core.left, Core.right, val_map, val_via, val_bind, val_call]
  cases val (fun z => val H (C.layer (.inl z))) (F.truth.at' (C.key pk) x) <;>
    simp only [Option.elim_some, Option.elim_none, val_pure, val_bind, val_map, val_via, val_call, Option.map_some, Option.map_none]
end
section
variable {In Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {X : Keys.Expand T V'} {e : (z : Z') → Prog Z V (V' z)} {he h₁ h₂}
  (g : (z : _) → Two (AsconVrf.Ans X In) V z)
variable (e) in
/-- The tables that the code of the key reads. -/
def keyTab : (z : _) → Two (AsconVrf.Ans X In) V' z | .inl z => g (.inl z) | .inr z => val (fun c => g (.inr c)) (e z)
def keyLaw (t : (z : _) → Two (AsconVrf.Ans X In) V' z) : PMF (AsconVrf.PK × Keys.Key) :=
  (unif _).bind fun s => (unif Keys.Key).bind fun k => (fixed t (X.commit _ s k)).map (·, k)
def keyTruth (t : (z : _) → Two (AsconVrf.Ans X In) V' z) (pk : AsconVrf.PK) (x : In) : Option Block :=
  if c : ∃ k, T.Opens (val t (X.read _ pk)) pk k then some (fn c.choose (t (.inl (.inr (pk, x))))) else none
theorem frame_keygen : fixed g (frame X In e he h₁ h₂).keygen = keyLaw (keyTab e g) := by
  rw [keyLaw]
  simp only [Vrf.Math.fixed_seq, Vrf.Math.fixed_sample, Vrf.Math.fixed_map]
  refine congrArg _ (funext fun s => congrArg _ (funext fun k => congrArg _ (Vrf.Math.fixed_via _ _ _ ?_ _)))
  exact fun | .inl _ => rfl | .inr z => (Vrf.Math.fixed_right ..).trans (fixed_eq_val _ (he z))
theorem frame_truth (pk x) : val g ((frame X In e he h₁ h₂).truth.at' pk x) = keyTruth (keyTab e g) pk x := by
  have : val g (run e (X.read _ pk)) = val (keyTab e g) (X.read _ pk) := (val_via ..).trans <|
    congrArg (val · _) (funext fun | .inl _ => rfl | .inr z => (val_via ..).trans rfl)
  rw [keyTruth, ← this]
  simp only [Frame.truth, val_bind, val_pure]; rfl
end
variable {s s' : Size} {H : Tables s} {H' : Tables s'}
theorem Alike.keyTab (h : Alike H H') : keyTab (AsconVrf.shared (P s (Slice U8))) (fun z => val H (layer s text (.inl z))) =
    keyTab (AsconVrf.shared (P s' (Slice U8))) fun z => val H' (layer s' text (.inl z)) := funext fun
  | .inl (.inl (.point _)) => congrArg Coded.state (congrFun h.1 _)
  | .inl (.inl (.first _)) => congrFun h.2.1 _
  | .inl (.inl (.second ..)) => congrFun h.2.2.1 _
  | .inl (.inr (_, _)) => congrArg Coded.state (congrFun h.2.2.2.1 _)
  | .inr (.inl c) => h.2.2.2.2.2 c
theorem at_keygen (H : Tables s) : fixed (fun z => val H (layer s text (.inl z))) (aesFrame _ (P s (Slice U8))).keygen =
    keyLaw (keyTab (AsconVrf.shared (P s (Slice U8))) fun z => val H (layer s text (.inl z))) := by
  with_reducible exact frame_keygen _
theorem at_truth (H : Tables s) (pk x) : val (fun z => val H (layer s text (.inl z))) ((aesFrame _ (P s (Slice U8))).truth.at' pk x) =
    keyTruth (keyTab (AsconVrf.shared (P s (Slice U8))) fun z => val H (layer s text (.inl z))) pk x := by
  with_reducible exact frame_truth _ pk x
theorem model_keygen (H : Tables s) : fixed H (model s).keygen =
    (keyLaw (keyTab (AsconVrf.shared (P s (Slice U8))) fun z => val H (layer s text (.inl z)))).map (Prod.map (fun pk => ⟨key pk, length_key pk⟩) id) :=
  (written_keygen (writing s text) (layer_plain s) H).trans (congrArg (PMF.map _) (at_keygen H))
theorem model_truth (H : Tables s) (pk x) : val H ((truth s).at' pk x) =
    (keyTruth (keyTab (AsconVrf.shared (P s (Slice U8))) fun z => val H (layer s text (.inl z))) (keyAt pk.1) x).map
      fun y => str (shake H .output (claim text (keyAt pk.1) x y)) :=
  (written_truth (writing s text) (layer_plain s) H pk x).trans (congrArg (Option.map _) (at_truth H _ x))
theorem model_eval (H : Tables s) (pk k x) : val H ((model s).eval pk k x) = some (str (shake H .output (claim text (keyAt pk.1) x
    (fn k (Coded.state (shake H .input (key (keyAt pk.1) ++ text x))))))) := written_eval (writing s text) H pk k x
theorem oneFunction : OneFunction := fun _ _ H H' h =>
  ⟨(model_keygen H).trans (.trans (by rw [h.keyTab]) (model_keygen H').symm),
    fun pk k x => by rw [model_eval, model_eval, h.2.2.2.1, h.2.2.2.2.1],
    fun pk x => by rw [model_truth, model_truth, h.keyTab, h.2.2.2.2.1]⟩
open Rust WP in
theorem sameCalls_of (h2 : Generates) (h3 : Evaluates) : SameCalls := fun X X' p p' H H' _ _ h => by
  obtain ⟨a, c, -⟩ := oneFunction _ _ H H' h
  refine ⟨fun b => ?_, fun k x => ?_⟩
  · obtain ⟨f, hf, -, l⟩ := @h2 X p H _
    obtain ⟨f', hf', -, l'⟩ := @h2 X' p' H' _
    have e : arr 33#usize (Rust.fixed 33 b.val) = b := Std.Array.ext _ _ (bytes_injective ((bytes_arr ..).trans (ofFn_fixed _ _ (by simp))))
    obtain ⟨b', -, m⟩ := (PMF.mem_support_map_iff ..).1 ((l.symm.trans (a.trans l')) ▸
      (PMF.mem_support_map_iff ..).2 ⟨Rust.fixed 33 b.val, PMF.mem_support_uniformOfFintype _, rfl⟩)
    rw [e] at m
    have m : f' (arr 33#usize b') = f b := (owner_self (size p') _).symm.trans
      ((congrArg (fun y : _ × _ => owner y.1 y.2) m).trans (owner_self (size p) _))
    obtain rfl := Result.ok_injective ((hf' _).2.1.symm.trans (m ▸ (hf b).2.1))
    rw [(hf _).1, (hf' _).1, m]
  · obtain ⟨y, e, u⟩ := spec_imp_exists (@h3 X p H _ k x)
    obtain ⟨y', e', u'⟩ := spec_imp_exists (@h3 X' p' H' _ k x)
    rw [e, e', Std.Array.ext _ _ (bytes_injective (Option.some.inj (u.symm.trans ((c _ _ x).trans u'))))]
end VrfRefine.AsconVrf
