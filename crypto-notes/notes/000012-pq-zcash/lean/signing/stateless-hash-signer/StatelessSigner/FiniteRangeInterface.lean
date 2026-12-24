import StatelessSigner.Correctness
/-! The interface on the finite types of addresses and secrets in range. -/
open Finset BigOperators
namespace HashSigs
theorem Abs.pub_of_open {Ad Sec Val Out : Type} (A : Abs Ad Sec Val Out) {V T}
    (h : ∀ c ∈ A.kids T, ¬ A.hid V c) : ¬ A.hid V (.inl T) := fun hT => by
  obtain ⟨c, h1, h2, _⟩ := A.hid_up V T hT; exact h c h1 h2
theorem Abs.top_pub {Ad Sec Val Out : Type} (A : Abs Ad Sec Val Out) (V) : ¬ A.hid V (.inl A.top) :=
  A.pub_of_open (A.top_open V)
namespace Par
variable {Γ Val Out Y : Type} (π : Par Γ Val Out Y)
abbrev AdF := {T : Addr Γ // π.ok T}
abbrev SecF := {s : Sec // π.okS s}
def valC : π.AdF ⊕ π.SecF → Addr Γ ⊕ Sec := Sum.map Subtype.val Subtype.val
theorem valC_inj : Function.Injective π.valC :=
  Function.Injective.sumMap Subtype.val_injective Subtype.val_injective
def liftC : (c : Addr Γ ⊕ Sec) → π.okC c → π.AdF ⊕ π.SecF
  | .inl T, h => .inl ⟨T, h⟩
  | .inr s, h => .inr ⟨s, h⟩
theorem val_lift (c h) : π.valC (π.liftC c h) = c := by cases c <;> rfl
def kidsF (T : π.AdF) : List (π.AdF ⊕ π.SecF) :=
  (π.kids T.1).attach.map fun c => π.liftC c.1 (π.ok_kids T.2 c.2)
theorem kidsF_val (T) : (π.kidsF T).map π.valC = π.kids T.1 := by
  simp only [kidsF, List.map_map, Function.comp_def, val_lift]; exact List.attach_map_subtype_val _
theorem mem_kidsF {T c} : c ∈ π.kidsF T ↔ π.valC c ∈ π.kids T.1 := by
  rw [← kidsF_val, List.mem_map_of_injective π.valC_inj]
theorem kidsF_single {T c} (h : π.kids T.1 = [π.valC c]) : π.kidsF T = [c] :=
  List.map_injective_iff.2 π.valC_inj (by rw [kidsF_val, h]; rfl)
open Classical in
noncomputable def code (T : Addr Γ) : π.AdF := if h : π.ok T then ⟨T, h⟩ else ⟨π.top, π.ok_top⟩
theorem code_ok {T} (h : π.ok T) : π.code T = ⟨T, h⟩ := dif_pos h
theorem code_val (T : π.AdF) : π.code T.1 = T := π.code_ok T.2
theorem ext_congr {V V' : π.AdF → Out} (h : ∀ T : π.AdF, ¬ π.hid (V ∘ π.code) (.inl T.1) → V' T = V T) :
    ∀ T, ¬ π.hid (V ∘ π.code) (.inl T) → (V' ∘ π.code) T = (V ∘ π.code) T := by
  intro T hT
  by_cases ho : π.ok T
  · apply h; rw [π.code_ok ho]; exact hT
  · apply h; rw [code, dif_neg ho]; exact id
noncomputable def absF : Abs π.AdF π.SecF Val Out where
  tr := π.tr
  kids := π.kidsF
  rank T := π.rank T.1
  rank_lt T T' h := π.graph.rank_lt _ _ (π.mem_kidsF.1 h)
  top := ⟨π.top, π.ok_top⟩
  hid V c := π.hid (V ∘ π.code) (π.valC c)
  hit V T := π.hit (V ∘ π.code) T.1
  isF s := π.abs.isF s.1
  sel D := {s | s.1 ∈ π.sel D}
  leaf s := π.code (π.abs.leaf s.1)
  sel_F D s h := π.abs.sel_F D _ h
  leaf_kids := by
    rintro ⟨s, hs⟩ ⟨I, i, J, rfl⟩
    apply kidsF_single
    rw [π.code_ok (T := π.abs.leaf (.fors I i J)) ⟨hs.1, hs.2.1, Nat.zero_le _, hs.2.2⟩]; rfl
  leaf_only s T h1 h2 := by
    rw [← π.abs.leaf_only s.1 T.1 h1 (π.mem_kidsF.1 h2), code_val]
  hid_F V s h := π.abs.hid_F _ _ h
  hid_single V T c h1 h2 := π.kidsF_single (π.abs.hid_single _ _ _ (π.mem_kidsF.1 h1) h2)
  hid_up V T h := by
    obtain ⟨c, h1, h2, h3⟩ := π.abs.hid_up _ T.1 h
    refine ⟨π.liftC c (π.ok_kids T.2 h1), π.mem_kidsF.2 (by rw [val_lift]; exact h1),
      by rw [val_lift]; exact h2, fun s hs => h3 s.1 ?_⟩
    rw [← π.val_lift c (π.ok_kids T.2 h1), hs]; rfl
  hid_congr V V' h := by
    funext c; exact congrFun (π.abs.hid_congr _ _ (π.ext_congr h)) _
  hit_congr V V' T h hT := π.abs.hit_congr _ _ _ (π.ext_congr h) hT
  top_open V c h := π.abs.top_open _ _ (π.mem_kidsF.1 h)
  hit_top V o := by
    rw [← π.code_ok π.ok_top, show V (π.code π.top) = (V ∘ π.code) π.abs.top from rfl,
      ← π.abs.hit_top, π.code_ok π.ok_top]; rfl
  hit_edge V T c o h1 h2 := by
    have := π.abs.hit_edge _ _ _ o (π.mem_kidsF.1 h1) h2
    rw [Function.comp, code_val] at this; exact this

variable [Inhabited Val]
open Classical in
noncomputable def extS (S : π.SecF → Val) (s : Sec) : Val := if h : π.okS s then S ⟨s, h⟩ else default
theorem cell_val (V S c) : π.graph.cell (V ∘ π.code) (π.extS S) (π.valC c) = π.absF.cell V S c := by
  rcases c with T | s
  · exact congrArg π.tr (congrArg V (π.code_val T))
  · exact dif_pos s.2
theorem msg_val (V S) (T : π.AdF) :
    π.graph.msg (V ∘ π.code) (π.extS S) T.1 = π.absF.msg V S T := by
  show (π.kids T.1).map _ = (π.kidsF T).map _
  rw [← kidsF_val, List.map_map]
  exact List.map_congr_left fun c _ => π.cell_val V S c
/-- The table of the scheme is the table of the finite interface. -/
theorem tab_val (h : π.AdF → List Val → Out) (S) (T : π.AdF) :
    π.graph.tab (fun T => h (π.code T)) (π.extS S) T.1 = π.absF.tab h S T := by
  have := π.absF.tab_unique (h := h) (S := S)
    (V := fun T => π.graph.tab (fun T => h (π.code T)) (π.extS S) T.1) ?_
  · rw [this]
  intro T
  rw [Graph.tab_eq, code_val, ← msg_val]; congr 1
  apply Graph.msg_congr
  rintro (c | c) hc
  · simp only [Graph.cell, Function.comp]; rw [π.code_ok (π.ok_kids T.2 hc)]
  · rfl
theorem desc_val {V S D} {ev : Addr Γ → List Val → Out → Prop} {ev'}
    (he : ∀ T M o, ev T M o → π.ok T ∧ ev' (π.code T) M o)
    (h : π.abs.Desc (V ∘ π.code) (π.extS S) ev D) : π.absF.Desc V S ev' D := by
  rcases h with ⟨T, M, o, a, b, c, d, e⟩ | ⟨T, z, o, a, b, c, x, d, e, f⟩ | h
  · obtain ⟨ho, a⟩ := he _ _ _ a
    rw [π.code_ok ho] at a
    refine .inl ⟨_, M, o, a, b, fun x hx => c _ (π.mem_kidsF.1 hx), ?_, ?_⟩
    · rw [d]; exact (congrArg List.length (π.kidsF_val ⟨T, ho⟩)).symm.trans (List.length_map _)
    · rw [← msg_val]; exact e
  · obtain ⟨ho, a⟩ := he _ _ _ a
    rw [π.code_ok ho] at a
    refine .inr (.inl ⟨_, z, o, a, b, c, π.liftC x (π.ok_kids ho d),
      π.mem_kidsF.2 (by rw [val_lift]; exact d), ?_, fun s hs => f s.1 ?_⟩)
    · show π.hid _ _; rw [val_lift]; exact e
    · rw [← π.val_lift x (π.ok_kids ho d), hs]; rfl
  · refine .inr (.inr fun s hs => ?_)
    obtain ⟨z, o, a, b⟩ := h s.1 hs
    obtain ⟨ho, a⟩ := he _ _ _ a
    refine ⟨z, o, a, ?_⟩
    show π.hit _ (π.code _).1 _
    rw [π.code_ok ho]; exact b

omit [Inhabited Val]
theorem hs_le {l} (h : l < π.L) : π.cum l + π.hs l ≤ π.cum π.L := π.cum_succ l ▸ π.cum_mono h
instance [Finite Γ] : Finite π.AdF := by
  have := Nat.two_pow_pos π.a
  have := Nat.two_pow_pos (π.cum π.L)
  let B := π.L + π.a + π.k + π.v + π.w + π.cum π.L + 2 ^ π.cum π.L + 2 ^ π.a + 7
  let g : Fin B × Fin B × Fin B × Fin B × Fin B × Option Γ → Addr Γ := fun x =>
    match x.1.1, x.2.2.2.2.2 with
    | 0, _ => .chain x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
    | 1, _ => .leaf0 x.2.1 x.2.2.1
    | 2, _ => .node x.2.1 x.2.2.1 x.2.2.2.1
    | 3, some γ => .dg x.2.1 x.2.2.1 γ
    | 4, _ => .fnode x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
    | _, _ => .fkey x.2.1
  refine Finite.of_surjective (π.code ∘ g) ?_
  rintro ⟨T, hT⟩
  suffices ∃ x, g x = T by obtain ⟨x, rfl⟩ := this; exact ⟨x, π.code_ok hT⟩
  have p2 : ∀ {x n}, x < 2 ^ n → n ≤ π.cum π.L → x < 2 ^ π.cum π.L :=
    fun a b => a.trans_le (Nat.pow_le_pow_right (by omega) b)
  have z : ∀ n, n < 7 → n < B := fun n h => by omega
  rcases T with ⟨l, α, i, p⟩ | ⟨l, α⟩ | ⟨l, j, β⟩ | ⟨l, α, γ⟩ | ⟨I, i, j, β⟩ | I
  · obtain ⟨a, b, c, d⟩ := hT; have := p2 b (π.cum_mono a)
    exact ⟨(⟨0, z _ (by omega)⟩, ⟨l, by omega⟩, ⟨α, by omega⟩, ⟨i, by omega⟩, ⟨p, by omega⟩, none), rfl⟩
  · obtain ⟨a, b⟩ := hT; have := p2 b (π.cum_mono a)
    exact ⟨(⟨1, z _ (by omega)⟩, ⟨l, by omega⟩, ⟨α, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, none), rfl⟩
  · obtain ⟨a, b, c⟩ := hT; have := π.hs_le a; have := p2 c (by omega)
    exact ⟨(⟨2, z _ (by omega)⟩, ⟨l, by omega⟩, ⟨j, by omega⟩, ⟨β, by omega⟩, ⟨0, by omega⟩, none), rfl⟩
  · obtain ⟨a, b⟩ := hT; have := p2 b (π.cum_mono a)
    exact ⟨(⟨3, z _ (by omega)⟩, ⟨l, by omega⟩, ⟨α, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, some γ), rfl⟩
  · obtain ⟨a, b, c, d⟩ := hT
    have : β < 2 ^ π.a := d.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    exact ⟨(⟨4, z _ (by omega)⟩, ⟨I, by omega⟩, ⟨i, by omega⟩, ⟨j, by omega⟩, ⟨β, by omega⟩, none), rfl⟩
  · have : I < 2 ^ π.cum π.L := hT
    exact ⟨(⟨5, z _ (by omega)⟩, ⟨I, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, none), rfl⟩
instance : Finite π.SecF := by
  have := Nat.two_pow_pos π.a
  have := Nat.two_pow_pos (π.cum π.L)
  let B := π.L + π.k + π.v + 2 ^ π.cum π.L + 2 ^ π.a + 1
  let g : Bool × Fin B × Fin B × Fin B → Sec := fun x =>
    match x.1 with
    | true => .start x.2.1 x.2.2.1 x.2.2.2
    | false => .fors x.2.1 x.2.2.1 x.2.2.2
  refine (Set.finite_range g).subset (t := {s | π.okS s}) ?_
  rintro (⟨l, α, i⟩ | ⟨I, i, J⟩) ⟨a, b, c⟩
  · have := b.trans_le (Nat.pow_le_pow_right (by omega) (π.cum_mono a))
    exact ⟨(true, ⟨l, by omega⟩, ⟨α, by omega⟩, ⟨i, by omega⟩), rfl⟩
  · exact ⟨(false, ⟨I, by omega⟩, ⟨i, by omega⟩, ⟨J, by omega⟩), rfl⟩
noncomputable instance [Finite Γ] : Fintype π.AdF := Fintype.ofFinite _
noncomputable instance : Fintype π.SecF := Fintype.ofFinite _
end Par
end HashSigs
