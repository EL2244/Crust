import VrfRefine.AsconRingRaw.Statement
import VrfRefine.AsconRingHash.Proof.Cuts
import VrfRefine.AsconRing.Proof.GamesTurn
import VrfRefine.Raw.Proof.Cells
import VrfRefine.Raw.Proof.Run
/-! # The strings of the crate are sound cells, and their table is the table of the streams -/
noncomputable section
namespace VrfRefine.AsconRingRaw
open Aeneas Aeneas.Std Classical ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Core
open Common hiding Out
open VrfRefine.AsconRing hiding Family Owns Asks truth AnyKey Honest Secret tables logged reaches Unbiased
open VrfRefine.AsconRingHash hiding tables table back cut
open VrfRefine.AsconRingHash (tables)
open VrfRefine.Raw (Mean Under)
variable {κ : Cutter} {L : ℕ}
theorem unif_bits {B : Type} [Fintype B] {p : B → ℕ} (hp : p.Injective) (h : ∀ i, p i < 8 * L) :
    (unif (Fin L → Fin 256)).map (fun v i => sb (stream v) (p i)) = unif (B → Bool) := by
  let e : (Fin L → Fin 256) ≃ (Fin L × Fin 8 → Bool) :=
    (Equiv.piCongrRight fun _ => ((bitsWord 8).trans BitVec.equivFin.toEquiv).symm).trans (Equiv.curry ..).symm
  let q (i : B) : Fin L × Fin 8 := (⟨p i / 8, by have := h i; omega⟩, ⟨p i % 8, by omega⟩)
  rw [← Raw.Proof.unif_comp (e := q) fun i j u => hp (by simp only [q, Prod.mk.injEq, Fin.ext_iff] at u; omega)]
  refine .trans ?_ ((PMF.map_comp ..).symm.trans (congrArg _ ((unif_map_equiv e).trans unif_inst)))
  refine congrArg (PMF.map · _) (funext₂ fun v i => ?_)
  rw [sb, stream, dif_pos (q i).1.2]; rfl
theorem named_inj {y y' x} (h : named y = some x) (h' : named y' = some x) : y = y' := by
  rcases y with ((a | ⟨⟨⟩⟩) | c) | a <;> rcases y' with ((a' | ⟨⟨⟩⟩) | c') | a'
  · cases h; cases h'; rfl
  · cases h; exact absurd h' (cuts.2.1 _ _ _ 0).1
  · cases h; cases h'
  · cases h'; exact absurd h (cuts.2.1 _ _ _ 0).1
  · rw [cuts.1 c c' x h h']
  · cases h'; exact absurd h ((cuts.2.1 _ _ none _).2 _)
  · cases h; cases h'
  · cases h; exact absurd h' ((cuts.2.1 _ _ none _).2 _)
  · cases h; injection h' with h'; injection h' with u v; rw [Prod.ext u v]
theorem cut_hash {b j x} (h : use b j = some x) (f) : cut κ (.inl (.inr ⟨b, j⟩)) f = κ.e b j x h (bits f) := by
  have e : ∃ x, use b j = some x := ⟨x, h⟩
  have k {x'} (u : use b j = some x') : κ.e b j x' u = κ.e b j x h := by cases h.symm.trans u; rfl
  exact (dif_pos e).trans (congrArg (· (bits f)) (k e.choose_spec))
theorem singles (hL : 9624 ≤ L) : (cells κ L).Sound (coins L) (fun y => unif (Calls κ.ω y)) 1 ∧ ∀ G rest y,
    (cells κ L).table G rest y = @ite _ (named y ≠ none) (propDecidable _) (cut κ y (stream (G ((named y).elim [] Use.string)))) (rest y) := by
  refine Raw.Proof.singles _ _ (Long L) _ _ _ _ _ _ (fun y y' h h' e => ?_) fun y h => ?_
  · obtain ⟨x, h⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨x', h'⟩ := Option.ne_none_iff_exists'.1 h'
    rw [h, h'] at e
    exact named_inj h (string_inj e ▸ h')
  · rcases y with ((a | e) | ⟨b, j⟩) | a
    · obtain ⟨B, p, e, hp, hb, h⟩ := picks_block
      have : Finite B := .of_injective (β := Fin 320) (fun i => ⟨p i, (hb i).2⟩) fun _ _ u => hp (congrArg Fin.val u)
      have := Fintype.ofFinite B
      refine Eq.trans ?_ ((unif_map_equiv e).trans unif_inst)
      rw [← unif_bits (L := L) hp fun i => (hb i).2.trans_le (by omega), PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun v => (h _).trans (congrArg e (funext fun i => lead_bit _ (hb i).2)))
    · exact e.elim
    · obtain ⟨x, h⟩ := Option.ne_none_iff_exists'.1 h
      have := κ.ω.finU b; have := κ.ω.neU b
      refine Eq.trans ?_ ((PMF.map_comp ..).symm.trans ((congrArg (PMF.map (κ.e b j x h)) ((unif_bits (L := L) Fin.val_injective
        fun i : Fin 76992 => i.2.trans_le (by omega)).trans unif_inst)).trans ((unif_map_equiv _).trans unif_inst)))
      exact congrArg (PMF.map · _) (funext fun v => cut_hash h _)
    · have u := Raw.Proof.unif_comp (A := Fin 256) (Fin.castLE_injective (show 32 ≤ L by omega))
      refine Eq.trans ?_ (u.trans unif_inst)
      exact congrArg₂ PMF.map (funext₂ fun v (i : Fin 32) => dif_pos (i.2.trans_le (by omega))) unif_inst
theorem table_at (hL : 9624 ≤ L) (G rest) {y x} (h : named y = some x) : (cells κ L).table G rest y = cut κ y (stream (G x.string)) := by
  refine ((singles hL).2 G rest y).trans ?_
  rw [if_pos (by simp [h]), h]; rfl
theorem table_tables (hL : 9624 ≤ L) (G rest) :
    ∃ fill, AsconRing.tables (under ((cells κ L).table G rest)) = tables (stream ∘ G) .Shake fill := by
  obtain ⟨fill, e⟩ := κ.cuts (stream ∘ G) (fun c => (cells κ L).table G rest (.inl (.inr c))) fun b j x h =>
    (table_at hL G rest (y := .inl (.inr ⟨b, j⟩)) h).trans (cut_hash h _)
  refine ⟨fill, ?_⟩
  show Tables.mk _ _ _ = ⟨_, (tables (stream ∘ G) .Shake fill).g, _⟩
  rw [e, funext (under_hash _)]
  congr 1
  · exact funext fun a => table_at hL G rest (y := .inl (.inl (.inl a))) rfl
  · exact funext₂ fun x v => table_at hL G rest (y := .inr (x, v)) rfl
theorem plain_fill (F u fill fill') {z} (h : Called z) : plain F u fill z = plain F u fill' z := by
  rcases z with _ | _ | _ | _ | _ | ⟨_, _ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _
  case node => simp only [plain, dif_pos (show _ < 22528 from h)]
  case label.some => exact nomatch h
  case salt | coins | keyed | first | next | ask => exact h.elim
  all_goals rfl
/-- The code reads no point that is filled. -/
theorem refill {X F u fill} (h : Computes X u (tables F u fill)) (fill') : Computes X u (tables F u fill') := by
  have a (z) (c : Called z) : (tables F u fill').g z = (tables F u fill).g z := by
    rw [(unfolds F u fill').2.2 z c, (unfolds F u fill).2.2 z c, plain_fill F u _ fill c]
  have s (R x m v r) : (tables F u fill').g (.salt ((tables F u fill').st R x m v) r) = (tables F u fill).g (.salt ((tables F u fill).st R x m v) r) :=
    ((unfolds F u fill').1 ..).trans ((unfolds F u fill).1 ..).symm
  have f (σ l c γ) : (tables F u fill').g (.first none σ (l, c, γ) ()) = (tables F u fill).g (.first none σ (l, c, γ) ()) :=
    ((unfolds F u fill').2.1 ..).trans ((unfolds F u fill).2.1 ..).symm
  refine ⟨h.key, h.point, h.output, h.ring, fun _ _ _ _ => s .. ▸ h.salt _ _ _ _, fun d p r c => WP.spec_mono (h.nodes d p r c) fun o e i hi => ?_,
    fun d p r x c => WP.spec_mono (h.leaves d p r x c) fun o e i => ?_, fun d l c c' => WP.spec_mono (h.labels d l c c') fun o e => ⟨e.1, fun i m => ?_⟩,
    fun d c b k k' => f .. ▸ h.first d c b k k', fun d => a (.one _) trivial ▸ h.matrix d, fun d _ _ => a (.second ..) trivial ▸ h.second ..,
    fun d => a (.chi _) trivial ▸ h.weights d, fun d _ _ => a (.third ..) trivial ▸ h.third ..,
    fun d k c => WP.spec_mono (h.grind d k c) fun o e i hi c u => ?_⟩
  · rw [a (.node ..) (c i hi)]; exact e i hi
  · rw [a (.leaf ..) trivial]; exact e i
  · rw [a (.label _ none ..) rfl]; exact e.2 i m
  · rw [a (.delta ..) trivial, a (.grind ..) trivial]; exact e i hi c u
theorem computes_at (hL : 9624 ≤ L) {X : (Bytes → Fin L → Fin 256) → Ext} (hX : Family X) (G rest) :
    Computes (X G) .Shake (AsconRing.tables (under ((cells κ L).table G rest))) :=
  let ⟨_, e⟩ := table_tables hL G rest; let ⟨_, h⟩ := hX G; e ▸ refill h _

/-! ## Counts -/
def sort : ((Option In ⊕ Empty) ⊕ Σ b : Hash, Fin b.calls) ⊕ In × Block → Fin 3 | .inl (.inl _) => 0 | .inl (.inr _) => 1 | .inr _ => 2
theorem kind_named {y x} (h : named y = some x) : kind x.string = sort y := by
  rcases y with ((a | e) | c) | a
  · cases h; cases a <;> rfl
  · cases h
  · rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨_ | _⟩
    case point => exact absurd h (cuts.2.1 _ _ _ 0).1
    case output => exact absurd h ((cuts.2.1 _ _ none _).2 _)
    all_goals rfl
  · cases h; rfl
theorem back_calls {m' : Bytes → Bool} {m} (h : ∀ y x, named y = some x → m y → m' x.string) (s t) :
    ((bridge κ L).back s t).Calls (onBelow m) (1 * (m' s).toNat) := by
  refine .map ?_
  split
  · rename_i e
    obtain ⟨x, u⟩ := Option.ne_none_iff_exists'.1 e.choose.2
    have : s = x.string := (List.mem_singleton.1 e.choose_spec).trans (congrArg (·.elim [] Use.string) u)
    refine ⟨?_, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩
    show (m e.choose.1).toNat ≤ _
    cases c : m e.choose.1
    exacts [Nat.zero_le _, by rw [this, h _ x u c]; rfl]
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
variable {I C α : Type} {RC : C → Type}
theorem layer_calls {m' : Bytes → Bool} {m} (h : ∀ y x, named y = some x → m y → m' x.string) {A : I → Prog _ (Long L) α} {i n}
    (u : (A i).Calls m' n) : ((bridge κ L).layer.run A i).Calls m n :=
  calls_aside _ (.map ((Prog.Calls.serve (back_calls h) u _).mono (one_mul n).le))
theorem turn_counts {m' : Bytes ⊕ C → Bool} {m} (h : ∀ y x, named y = some x → m (.inl y) → m' (.inl x.string))
    (h' : ∀ c, m (.inr c) = m' (.inr c)) {A : I → Prog _ (Two (Long L) RC) α} {i n} (u : (A i).Calls m' n) : ((bridge κ L).turn A i).Calls m n := by
  refine calls_aside _ (.map ((Prog.Calls.serve (k := 1) (fun s t => ?_) u _).mono (one_mul n).le))
  rcases s with s | c
  · exact calls_via (by rintro (z | b) <;> exact ⟨le_rfl, fun _ => trivial⟩) (back_calls (m' := fun s => m' (.inl s)) h s t)
  · exact ⟨(congrArg Bool.toNat (h' c)).le.trans (one_mul _).ge, fun _ => trivial⟩
theorem layer_leaves {S Q : Type} {B : S → Type} {R : Q → Type} (b : Raw.Bridge B R) {A : I → Prog S B α} {i P} (h : Leaves P (A i)) :
    Leaves P (b.layer.run A i) := by
  rw [Raw.Proof.layer_run]
  exact Vrf.Nizk.leaves_map_iff.2 (Vrf.Nizk.leaves_served (Vrf.Nizk.leaves_map_iff.2 (Vrf.Nizk.leaves_served h _ _)) _ _)
theorem owns {A a h q n} (f : Owns A a h q n) : AsconRing.Owns ((bridge κ L).layer.run A) a h q n := by
  refine ⟨layer_calls (fun y x e c => ?_) f.1, layer_calls (fun y x e c => ?_) f.2.1, layer_calls (fun y x e c => ?_) f.2.2.1,
    layer_leaves _ f.2.2.2⟩ <;>
    rw [kind_named e] <;> rcases y with (_ | _) | _ <;> first | rfl | cases c
theorem asks {A : I → Prog _ (Two (Long L) RC) α} {a h q n} (f : Asks A a h q n) : AsconRing.Asks ((bridge κ L).turn A) a h q n := fun i => by
  refine ⟨turn_counts (fun y x e c => ?_) (fun _ => rfl) (f i).1, turn_counts (fun y x e c => ?_) (fun _ => rfl) (f i).2.1,
    turn_counts (fun y x e c => ?_) (fun _ => rfl) (f i).2.2.1, turn_counts (fun _ _ _ c => Bool.noConfusion c) (fun _ => rfl) (f i).2.2.2⟩ <;>
    rw [onBelow, Sum.elim_inl, kind_named e] <;> rcases y with (_ | _) | _ <;> first | rfl | cases c
end VrfRefine.AsconRingRaw
