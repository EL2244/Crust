import StatelessSigner.SchemeInterface
import StatelessSigner.SharedRealSteps
/-! The scheme with values of several widths (compressing chains) meets the interface.
Val holds the widest words; a digest is a function of the value. -/
open Finset BigOperators Classical
namespace HashSigs.Par
variable {Γ Val Out Y : Type} (π : Par Γ Val Out Y)
theorem ok_setcC {T} (h : π.ok T) (γ) : π.ok (setc T γ) := by cases T <;> exact h
/-- Tweaks: addresses in range without the counter. -/
abbrev TwC (z : Γ) := {T : π.AdF // setc T.1 z = T.1}
def chFC : π.AdF → Option (π.SecF × ℕ)
  | ⟨.chain l α i p, h⟩ => some (⟨.start l α i, h.1, h.2.1, h.2.2.1⟩, p)
  | _ => none
noncomputable def cadrC (s : π.SecF) (p : ℕ) : π.AdF := match s.1 with
  | .start l α i => π.code (.chain l α i p)
  | _ => π.code π.top
theorem chF_someC {T c p} (h : π.chFC T = some (c, p)) :
    ∃ l α i, T.1 = .chain l α i p ∧ c.1 = .start l α i := by
  rcases T with ⟨_ | _ | _ | _ | _ | _, hT⟩ <;> cases h
  exact ⟨_, _, _, rfl, rfl⟩
def rkC : Addr Γ → ℕ
  | .chain l _ _ p => (π.L - l) * (π.w + 5 + π.cum π.L + π.a) + 1 + (π.w - p)
  | .leaf0 l _ => (π.L - l) * (π.w + 5 + π.cum π.L + π.a) + π.w + 2
  | .node l j _ => (π.L - l) * (π.w + 5 + π.cum π.L + π.a) + π.w + 3 + j
  | .dg l _ _ => (π.L - l) * (π.w + 5 + π.cum π.L + π.a)
  | .fnode _ _ j _ => j
  | .fkey _ => π.a + 1
theorem kid_factsC {T T' : Addr Γ} (ho : π.ok T) (h : Sum.inl T' ∈ π.kids T) :
    π.rkC T' < π.rkC T ∧ ¬ isdg T' ∧ ∀ l α i p, T' = .chain l α i (p + 1) → T = .chain l α i p := by
  rcases T with ⟨l, α, i, p⟩ | ⟨l, α⟩ | ⟨l, _ | j, β⟩ | ⟨l, α, γ⟩ | ⟨I, i, _ | j, β⟩ | I
  · obtain ⟨h1, rfl⟩ := π.xc_inl (List.mem_singleton.1 h); simp [rkC, isdg]; omega
  · obtain ⟨i, _, h⟩ := π.mem_ends (List.mem_of_mem_take h)
    obtain ⟨h1, rfl⟩ := π.xc_inl h; simp [rkC, isdg]; omega
  · rcases List.mem_cons.1 h with h | h
    · cases h; simp [rkC, isdg]
    · obtain ⟨i, _, h⟩ := π.mem_ends (List.mem_of_mem_drop h)
      obtain ⟨h1, rfl⟩ := π.xc_inl h; simp [rkC, isdg]; omega
  · simp only [kids, List.mem_cons, Sum.inl.injEq, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [rkC, isdg]
  · simp only [kids, List.mem_cons, Sum.inl.injEq, List.not_mem_nil, or_false] at h
    have e : π.L - l = π.L - (l + 1) + 1 := by have := ho.1; omega
    subst h; unfold root; split_ifs with hl
    · have := π.hs_le hl
      refine ⟨?_, by simp [isdg], by simp⟩
      simp only [rkC, e, Nat.succ_mul]; omega
    · refine ⟨?_, by simp [isdg], by simp⟩
      simp only [rkC, e, Nat.succ_mul]; omega
  · simp [kids] at h
  · simp only [kids, List.mem_cons, Sum.inl.injEq, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [rkC, isdg]
  · simp only [kids, List.mem_map, Sum.inl.injEq] at h
    obtain ⟨i, _, rfl⟩ := h; simp [rkC, isdg]
theorem kid_startC (hw : 0 < π.w) {T : Addr Γ} {l α i} (h : Sum.inr (.start l α i) ∈ π.kids T) :
    ∃ l α i p, T = .chain l α i p := by
  rcases T with ⟨l, α, i, p⟩ | ⟨l, α⟩ | ⟨l, _ | j, β⟩ | ⟨l, α, γ⟩ | ⟨I, i, _ | j, β⟩ | I
  · exact ⟨_, _, _, _, rfl⟩
  · obtain ⟨i, _, h⟩ := π.mem_ends (List.mem_of_mem_take h); simp [xc, hw] at h
  · rcases List.mem_cons.1 h with h | h
    · cases h
    · obtain ⟨i, _, h⟩ := π.mem_ends (List.mem_of_mem_drop h); simp [xc, hw] at h
  all_goals simp [kids] at h
/-- Digests are read off values, every value is the start of some output, chains are not empty. -/
structure WideC where
  lift : Val → Out
  tr_lift : ∀ x, π.tr (lift x) = x
  dv : Val → Y
  dig_tr : ∀ o, π.dig o = dv (π.tr o)
  w_pos : 0 < π.w
  k_pos : 0 < π.k
def same4 (V : Addr Γ → Out) (T : Addr Γ) (o : Out) : Prop :=
  ∀ l α γ g, T = .dg l α γ → π.gs V l α = some g → π.tr o = π.tr (V (.dg l α g))
/-- As absF; at type 4 a hit is read on the whole value. -/
noncomputable def absC : Abs π.AdF π.SecF Val Out :=
  { π.absF with
    hit V T o := π.absF.hit V T o ∧ π.same4 (V ∘ π.code) T.1 o
    hit_congr V V' T h g := by
      have e := fun l α γ => π.ext_congr h (.dg l α γ) id
      simp only [π.absF.hit_congr V V' T h g, same4, π.gs_congr (e _ _), e]
    hit_top V o := (and_iff_left (by rintro _ _ _ _ ⟨⟩)).trans (π.absF.hit_top V o)
    hit_edge V T c o a b := (and_iff_left (by
      rintro _ _ _ _ e
      rcases π.hid_kid (π.mem_kidsF.1 a) b with ⟨_, _, _, _, f, _⟩ | ⟨_, _, _, f, _⟩ <;> rw [e] at f <;> cases f)).trans
      (π.absF.hit_edge V T c o a b) }
variable {π} (W : π.WideC)
theorem gs_trC (V : Addr Γ → Out) (l α) : π.gs (fun T => W.lift (π.tr (V T))) l α = π.gs V l α := by
  simp only [gs, W.dig_tr, W.tr_lift]
theorem dgt_trC (V : Addr Γ → Out) (l α i) : π.dgt (fun T => W.lift (π.tr (V T))) l α i = π.dgt V l α i := by
  simp only [dgt, gs_trC, W.dig_tr, W.tr_lift]
noncomputable def extC (z : Γ) : MarkingChances.Ext π.absC (π.TwC z) Γ where
  lift := W.lift
  tr_lift := W.tr_lift
  hid_tr V := by
    funext c
    show π.hid (fun T => W.lift (π.tr ((V ∘ π.code) T))) _ = π.hid _ _
    rcases π.valC c with (_ | _ | _ | _ | _ | _) | _ | _ <;> simp only [hid, dgt_trC]
  hit_tr V T o h := by
    refine ⟨?_, (show π.same4 (fun T => W.lift (π.tr ((V ∘ π.code) T))) T.1 (W.lift (π.tr o)) by
      simpa only [same4, gs_trC, W.tr_lift] using h.2)⟩
    show π.hit (fun T => W.lift (π.tr ((V ∘ π.code) T))) T.1 (W.lift (π.tr o))
    replace h : π.hit (V ∘ π.code) T.1 o := h.1
    revert h
    rcases T.1 with _ | _ | _ | _ | _ | _ <;> simp only [hit, gs_trC, W.dig_tr, W.tr_lift] <;>
      first | exact id | exact fun h => ⟨fun e => by rw [h.2], h.2⟩
  tw T := ⟨⟨setc T.1 z, π.ok_setcC T.2 z⟩, setc_setc _ _ _⟩
  ctr T := getc z T.1
  adr τ γ := ⟨setc τ.1.1 γ, π.ok_setcC τ.1.2 γ⟩
  zero := z
  is4 τ := isdg τ.1.1
  adr_tw T := by rcases T with ⟨_ | _ | _ | _ | _ | _, hT⟩ <;> rfl
  tw_adr τ γ := Subtype.ext (Subtype.ext ((setc_setc _ _ _).trans τ.2))
  ctr_not4 T h := by
    rcases T with ⟨_ | _ | _ | _ | _ | _, hT⟩ <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ h
  kids_adr τ γ γ' := by rcases τ with ⟨⟨_ | _ | _ | _ | _ | _, hT⟩, _⟩ <;> rfl
  kid_not4 T T' h := (isdg_setc _ _).not.2 (π.kid_factsC T.2 (π.mem_kidsF.1 h)).2.1
  star f := π.search.find? fun γ => π.win (W.dv (f γ))
  hit_not4 V T o h1 h2 := by
    rw [← π.code_val T]
    rcases T with ⟨_ | _ | _ | _ | _ | _, hT⟩ <;> first | exact h2.1.2 | exact absurd ⟨_, _, _, rfl⟩ h1
  hit_4 V T o h1 h2 := by
    obtain ⟨T, hT⟩ := T
    obtain ⟨l, α, γ, rfl⟩ := (isdg_setc T z).1 h1
    obtain ⟨g, a, -⟩ := h2.1
    have b := h2.2 _ _ _ _ rfl a
    have e : ∀ γ, π.code (.dg l α γ) = ⟨.dg l α γ, hT⟩ := fun γ => π.code_ok (T := .dg l α γ) hT
    simp only [gs, Function.comp, e, W.dig_tr] at a b
    exact ⟨g, a, b⟩
  leaf_not4 := by
    rintro ⟨s, hs⟩ ⟨I, i, J, rfl⟩
    show ¬ isdg (setc (π.code (.fnode I i 0 J)).1 z)
    rw [π.code_ok (T := .fnode I i 0 J) ⟨hs.1, hs.2.1, Nat.zero_le _, hs.2.2⟩]; simp [isdg, setc]
  w := π.w
  cadr := π.cadrC
  ch := π.chFC
  dgt V s := match s.1 with
    | .start l α i => π.dgt (V ∘ π.code) l α i
    | _ => 0
  ch_iff T c p := by
    constructor
    · intro h
      obtain ⟨l, α, i, a, b⟩ := π.chF_someC h
      obtain ⟨T, hT⟩ := T; obtain ⟨c, hc⟩ := c; cases a; cases b
      exact ⟨(by rintro ⟨_, _, _, e⟩; cases e), hT.2.2.2, (π.code_ok hT).symm⟩
    · rintro ⟨a, b, rfl⟩
      rcases c with ⟨⟨l, α, i⟩ | _, hc⟩
      · show π.chFC (π.code (.chain l α i p)) = _
        rw [π.code_ok (T := .chain l α i p) ⟨hc.1, hc.2.1, hc.2.2, b⟩]; rfl
      · exact absurd ⟨_, _, _, rfl⟩ a
  ch_not4 T x h := by
    obtain ⟨l, α, i, a, b⟩ := π.chF_someC (c := x.1) (p := x.2) h
    rw [isdg_setc, a]; simp [isdg]
  kids_ch T c p h := by
    obtain ⟨l, α, i, a, b⟩ := π.chF_someC h
    obtain ⟨T, hT⟩ := T; obtain ⟨c, hc⟩ := c; cases a; cases b
    apply π.kidsF_single
    show [π.xc l α i (p + 1)] = _
    unfold xc; split_ifs with hp
    · show _ = [Sum.inl (π.code (.chain l α i (p + 1))).1]
      rw [π.code_ok (T := .chain l α i (p + 1)) ⟨hc.1, hc.2.1, hc.2.2, hp⟩]
    · rfl
  kids_nch T h := by
    obtain ⟨T, hT⟩ := T
    refine ⟨fun T' c p a b => ?_, fun s a => ?_⟩
    · obtain ⟨l, α, i, b, _⟩ := π.chF_someC b
      cases p with
      | zero => rfl
      | succ p => cases (π.kid_factsC hT (π.mem_kidsF.1 a)).2.2 _ _ _ _ b; cases h
    · rcases s with ⟨_ | _, hs⟩
      · obtain ⟨_, _, _, _, e⟩ := π.kid_startC W.w_pos (π.mem_kidsF.1 a); cases e; cases h
      · exact ⟨_, _, _, rfl⟩
  top_nch := rfl
  hid_inl V T := by
    constructor
    · intro h
      rcases T with ⟨_ | _ | _ | _ | _ | _, hT⟩ <;> first | exact h.elim | exact ⟨_, _, rfl, h.1⟩
    · rintro ⟨c, p, h, d⟩
      obtain ⟨l, α, i, a, b⟩ := π.chF_someC h
      obtain ⟨T, hT⟩ := T; obtain ⟨c, hc⟩ := c; cases a; cases b
      exact ⟨d, hT.2.2.2⟩
  hid_inr V s := by
    rcases s with ⟨_ | _, hs⟩
    · exact ⟨.inr, fun h => h.elim (by rintro ⟨_, _, _, e⟩; cases e) id⟩
    · exact ⟨fun _ => .inl ⟨_, _, _, rfl⟩, fun _ => trivial⟩
  rk T := π.rkC T.1
  rk_kids T T' h := (π.kid_factsC T.2 (π.mem_kidsF.1 h)).1
  dgt_dep V V' T c p h g := by
    obtain ⟨l, α, i, a, b⟩ := π.chF_someC h
    obtain ⟨T, hT⟩ := T; obtain ⟨c, hc⟩ := c; cases a; cases b
    refine π.dgt_congr (fun γ => ?_) i
    simp only [Function.comp, π.code_ok (T := .dg l α γ) ⟨hc.1, hc.2.1⟩]
    exact g _ rfl (by simp only [rkC]; omega)

variable {U Seed K P O M R C : Type} [Inhabited Γ] [Inhabited Val]
local notation "t" => π.ty U Seed K P O M R Unit
/-- Fixed functions. H matters at addresses in range only. -/
structure FnsC (π : Par Γ Val Out Y) (Seed K P O M R : Type) where
  B11 : Seed → K × K × P
  B9 : K → π.SecF → Val
  B12 : K → O × M → R
  H : P → π.AdF → List Val → Out
  H8 : P → R → Out → M → Out
  /-- wid c x: the word x has the width of the cell c. -/
  wid : π.AdF ⊕ π.SecF → Val → Prop
  H_wid : ∀ p T x, wid (.inl T) (π.tr (H p T x))
  B_wid : ∀ k s, wid (.inr s) (B9 k s)
  /-- At type 4 only the bits of the digest are kept. -/
  H_4 : ∀ p T T' x x', isdg T.1 → isdg T'.1 → π.dig (H p T x) = π.dig (H p T' x') → π.tr (H p T x) = π.tr (H p T' x')
variable (F : FnsC π Seed K P O M R)
noncomputable def FnsC.Hc (p : P) (T : Addr Γ) := F.H p (π.code T)
noncomputable def FnsC.vk (s : Seed) : Out := π.vkOf F.Hc (F.B11 s).2.2 (π.extS (F.B9 (F.B11 s).1))
noncomputable def FnsC.sign (s : Seed) (o : O) (m : M) : Option (P × R × π.Body) :=
  π.sign F.Hc F.H8 (F.B11 s).2.2 (π.extS (F.B9 (F.B11 s).1)) (F.B12 (F.B11 s).2.1 (o, m)) m
def FnsC.wfm (T : π.AdF) (x : List Val) : Prop := List.Forall₂ F.wid (π.kidsF T) x
/-- Every input of Vf has the widths of its address: the signature parses. -/
def FnsC.parses (vk : Out) (m : M) (σ : P × R × π.Body) : Prop :=
  ∀ e ∈ π.VfT F.Hc F.H8 vk m σ, F.wfm (π.code e.1) e.2
inductive GAnsC (π : Par Γ Val Out Y) (Seed P R : Type)
  | key (vk : Out) (p : P) | sig (σ : Option (P × R × π.Body)) | seed (s : Seed)
noncomputable def FnsC.game (sd : U → Seed) : MarkingChances.Qry t → GAnsC π Seed P R
  | .pub u => .key (F.vk (sd u)) (F.B11 (sd u)).2.2
  | .sign u o m => .sig (F.sign (sd u) o m)
  | .corrupt u => .seed (sd u)
/-- A forger with coins in C: n queries, then an output. -/
structure ForgerC (π : Par Γ Val Out Y) (U Seed K P O M R C : Type) where
  adv : C → List (MarkingChances.Qry (π.ty U Seed K P O M R Unit) × GAnsC π Seed P R) → MarkingChances.Qry (π.ty U Seed K P O M R Unit)
  out : C → List (MarkingChances.Qry (π.ty U Seed K P O M R Unit) × GAnsC π Seed P R) → U × M × P × R × π.Body
  n : ℕ
variable (A : ForgerC π U Seed K P O M R C)
def FnsC.Wins (c : C × (U → Seed)) : Prop :=
  let θ := run (A.adv c.1) (fun _ => F.game c.2) A.n
  let f := A.out c.1 θ
  (π.Vf F.Hc F.H8 (F.vk (c.2 f.1)) f.2.1 f.2.2 ∧ F.parses (F.vk (c.2 f.1)) f.2.1 f.2.2) ∧
    ¬ asked θ (.corrupt f.1) ∧ ∀ o, ¬ asked θ (.sign f.1 o f.2.1)
noncomputable def downC : MarkingChances.Ans t → GAnsC π Seed P R
  | .pub p vk _ => .key vk p
  | .sig p _ v r D => .sig (π.asm (U := U) (Seed := Seed) (K := K) (O := O) (M := M) (Msg := Unit) (.sig p v r D))
  | .seed s => .seed s
  | .stop => .sig none
theorem FnsC.vkOf_eq (p S) : π.vkOf F.Hc p (π.extS S) = π.absF.tab (F.H p) S π.absF.top :=
  π.tab_val (F.H p) S ⟨_, π.ok_top⟩
omit [Inhabited Γ] [Inhabited Val] in
theorem FnsC.desc {p S D} {E : π.AdF → List Val → Prop}
    (h : π.absF.Desc (π.absF.tab (F.H p) S) S (fun T x o => E T x ∧ F.H p T x = o) D) :
    π.absC.Desc (π.absF.tab (F.H p) S) S (fun T x o => E T x ∧ F.H p T x = o) D := by
  have k : ∀ T x, π.absF.hit (π.absF.tab (F.H p) S) T (F.H p T x) →
      π.absC.hit (π.absF.tab (F.H p) S) T (F.H p T x) := by
    rintro ⟨T, hT⟩ x g
    refine ⟨g, ?_⟩
    rintro l α γ y rfl e
    obtain ⟨y', a, b⟩ := g
    rw [e] at a; cases a
    simp only [Function.comp, π.code_ok (T := .dg l α y) hT] at b ⊢
    rw [Graph.tab_eq] at b ⊢
    exact F.H_4 _ _ _ _ _ ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩ b
  rcases h with ⟨T, x, o, ⟨a, rfl⟩, b, c⟩ | ⟨T, x, o, ⟨a, rfl⟩, b, c⟩ | h
  · exact .inl ⟨T, x, _, ⟨a, rfl⟩, k _ _ b, c⟩
  · exact .inr (.inl ⟨T, x, _, ⟨a, rfl⟩, k _ _ b, c⟩)
  · refine .inr (.inr fun s hs => ?_)
    obtain ⟨z, o, ⟨a, rfl⟩, b⟩ := h s hs
    exact ⟨z, _, ⟨a, rfl⟩, k _ _ b⟩
noncomputable def setupC (z : Γ) : MarkingChances.Setup t (π.TwC z) Γ (P × R × π.Body) C where
  A := π.absC
  X := extC W z
  B11 := F.B11
  B9 := F.B9
  B12 := F.B12
  H := F.H
  H8 x := F.H8 x.1 x.2.1 x.2.2.1 x.2.2.2
  vf vk m σ := π.Vf F.Hc F.H8 vk m σ ∧ F.parses vk m σ
  sp σ := σ.1
  sr σ := σ.2.1
  trc vk m σ := if F.parses vk m σ then (π.VfT F.Hc F.H8 vk m σ).map (Prod.map π.code id) else []
  last vk m σ := ((π.VfT F.Hc F.H8 vk m σ).getLast?.map Prod.snd).getD []
  descent := by
    rintro p S m ⟨p', r, b⟩ ⟨h, hpar⟩
    rw [if_pos hpar]
    by_cases hp : p' = p
    · subst hp
      refine .inr (F.desc (π.desc_val ?_ (π.descent (F.Hc p') b.raw (π.absF.tab (F.H p') S ∘ π.code) _ _ ?_)))
      · rintro T x o ⟨a, b, c⟩; exact ⟨a, List.mem_map.2 ⟨_, b, rfl⟩, c⟩
      · rw [Function.comp, π.code_ok π.ok_top]; exact h
    · obtain ⟨x, a, _, c⟩ := π.vf_last _ _ _ _ h
      refine .inl ⟨hp, ?_⟩
      simp only [VfT, a, Option.map_some, Option.getD_some]
      rw [FnsC.Hc, π.code_ok π.ok_top] at c; exact c
  s0 := ⟨.fors 0 0 0, by positivity, W.k_pos, by positivity⟩
  s0_F := ⟨_, _, _, rfl⟩
  adv c θ := A.adv c (θ.map (Prod.map id downC))
  out c θ := A.out c (θ.map (Prod.map id downC))
  n := A.n
omit [Inhabited Γ] [Inhabited Val] in
theorem signT_trC (V S D) : π.signT (fun T => W.lift (π.tr (V T))) S D = π.signT V S D := by
  have : π.graph.cell (fun T => W.lift (π.tr (V T))) S = π.graph.cell V S := by
    funext c; cases c
    · exact W.tr_lift _
    · rfl
  simp only [signT, gs_trC, dgt_trC, W.tr_lift, this]
theorem vk_setupC (z s) : (setupC W F A z).vk ((setupC W F A z).mat1 (F.B11 s)) = F.vk s :=
  ((setupC W F A z).vk_mat _ _ _).trans (F.vkOf_eq _ _).symm
theorem game_eqC (z sd q) : F.game sd q = downC ((setupC W F A z).real sd q) := by
  cases q with
  | pub u => exact congrArg (GAnsC.key · _) (vk_setupC W F A z _).symm
  | corrupt u => rfl
  | sign u o m =>
    refine congrArg GAnsC.sig (congrArg (Option.map _) (Eq.trans ?_ (π.signT_view _ _ _).symm))
    refine Eq.trans ?_ (signT_trC W (π.absF.tab (F.H _) _ ∘ π.code) _ _).symm
    show π.signT _ _ (F.H8 _ _ (F.vk _) _) = _
    rw [← vk_setupC W F A z]
    apply signT_congr
    · intro T h1 _; rw [Function.comp, π.code_ok h1]; exact π.tab_val _ _ ⟨T, h1⟩
    · intros; rfl
theorem wins_iffC (z c) : F.Wins A c ↔ (setupC W F A z).Win c := by
  unfold FnsC.Wins
  rw [run_map downC (A.adv c.1) (fun _ => (setupC W F A z).real c.2) _ A.n fun _ q => game_eqC W F A z c.2 q]
  simp only [asked_map, ← vk_setupC W F A z]; rfl
theorem wfC (z) : (setupC W F A z).Wf fun τ x => F.wfm τ.1 x := by
  have k : ∀ T : π.AdF, π.kidsF ((extC W z).tw T).1 = π.kidsF T := by
    rintro ⟨_ | _ | _ | _ | _ | _, hT⟩ <;> rfl
  refine ⟨fun vk m σ e he => ?_, fun s T => ?_⟩
  · simp only [setupC] at he; split_ifs at he with g
    · obtain ⟨e, a, rfl⟩ := List.mem_map.1 he
      show List.Forall₂ _ (π.kidsF ((extC W z).tw _).1) _
      rw [k]; exact g e a
    · simp at he
  · show List.Forall₂ _ (π.kidsF ((extC W z).tw _).1) ((π.kidsF T).map _)
    rw [k, List.forall₂_map_right_iff, List.forall₂_same]
    rintro (c | c) _
    · rw [MarkingChances.Setup.cell_V]; show F.wid _ (π.tr (π.absF.tab _ _ _)); rw [Graph.tab_eq]; exact F.H_wid _ _ _
    · exact F.B_wid _ _
end HashSigs.Par
