import StatelessSigner.RandomFunctionLink
import StatelessSigner.DescentEvents
/-! The scheme meets the abstract interface. -/
open Finset BigOperators Classical
namespace HashSigs.Par
variable {Γ Val Out : Type} (π : Par Γ Val Out Val)
def setc : Addr Γ → Γ → Addr Γ
  | .dg l α _, γ => .dg l α γ
  | T, _ => T
def getc (z : Γ) : Addr Γ → Γ
  | .dg _ _ γ => γ
  | _ => z
def isdg (T : Addr Γ) : Prop := ∃ l α γ, T = .dg l α γ
theorem ok_setc {T} (h : π.ok T) (γ) : π.ok (setc T γ) := by cases T <;> exact h
theorem setc_setc (T : Addr Γ) (a b) : setc (setc T a) b = setc T b := by cases T <;> rfl
theorem isdg_setc (T : Addr Γ) (a) : isdg (setc T a) ↔ isdg T := by cases T <;> simp [isdg, setc]
/-- Tweaks: addresses in range without the counter. -/
abbrev Tw (z : Γ) := {T : π.AdF // setc T.1 z = T.1}
def chF : π.AdF → Option (π.SecF × ℕ)
  | ⟨.chain l α i p, h⟩ => some (⟨.start l α i, h.1, h.2.1, h.2.2.1⟩, p)
  | _ => none
noncomputable def cadr (s : π.SecF) (p : ℕ) : π.AdF := match s.1 with
  | .start l α i => π.code (.chain l α i p)
  | _ => π.code π.top
theorem chF_some {T c p} (h : π.chF T = some (c, p)) :
    ∃ l α i, T.1 = .chain l α i p ∧ c.1 = .start l α i := by
  rcases T with ⟨_ | _ | _ | _ | _ | _, hT⟩ <;> cases h
  exact ⟨_, _, _, rfl, rfl⟩
def rk : Addr Γ → ℕ
  | .chain l _ _ p => (π.L - l) * (π.w + 5 + π.cum π.L + π.a) + 1 + (π.w - p)
  | .leaf0 l _ => (π.L - l) * (π.w + 5 + π.cum π.L + π.a) + π.w + 2
  | .node l j _ => (π.L - l) * (π.w + 5 + π.cum π.L + π.a) + π.w + 3 + j
  | .dg l _ _ => (π.L - l) * (π.w + 5 + π.cum π.L + π.a)
  | .fnode _ _ j _ => j
  | .fkey _ => π.a + 1
theorem kid_facts {T T' : Addr Γ} (ho : π.ok T) (h : Sum.inl T' ∈ π.kids T) :
    π.rk T' < π.rk T ∧ ¬ isdg T' ∧ ∀ l α i p, T' = .chain l α i (p + 1) → T = .chain l α i p := by
  rcases T with ⟨l, α, i, p⟩ | ⟨l, α⟩ | ⟨l, _ | j, β⟩ | ⟨l, α, γ⟩ | ⟨I, i, _ | j, β⟩ | I
  · obtain ⟨h1, rfl⟩ := π.xc_inl (List.mem_singleton.1 h); simp [rk, isdg]; omega
  · obtain ⟨i, _, h⟩ := π.mem_ends (List.mem_of_mem_take h)
    obtain ⟨h1, rfl⟩ := π.xc_inl h; simp [rk, isdg]; omega
  · rcases List.mem_cons.1 h with h | h
    · cases h; simp [rk, isdg]
    · obtain ⟨i, _, h⟩ := π.mem_ends (List.mem_of_mem_drop h)
      obtain ⟨h1, rfl⟩ := π.xc_inl h; simp [rk, isdg]; omega
  · simp only [kids, List.mem_cons, Sum.inl.injEq, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [rk, isdg]
  · simp only [kids, List.mem_cons, Sum.inl.injEq, List.not_mem_nil, or_false] at h
    have e : π.L - l = π.L - (l + 1) + 1 := by have := ho.1; omega
    subst h; unfold root; split_ifs with hl
    · have := π.hs_le hl
      refine ⟨?_, by simp [isdg], by simp⟩
      simp only [rk, e, Nat.succ_mul]; omega
    · refine ⟨?_, by simp [isdg], by simp⟩
      simp only [rk, e, Nat.succ_mul]; omega
  · simp [kids] at h
  · simp only [kids, List.mem_cons, Sum.inl.injEq, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [rk, isdg]
  · simp only [kids, List.mem_map, Sum.inl.injEq] at h
    obtain ⟨i, _, rfl⟩ := h; simp [rk, isdg]
theorem kid_start (hw : 0 < π.w) {T : Addr Γ} {l α i} (h : Sum.inr (.start l α i) ∈ π.kids T) :
    ∃ l α i p, T = .chain l α i p := by
  rcases T with ⟨l, α, i, p⟩ | ⟨l, α⟩ | ⟨l, _ | j, β⟩ | ⟨l, α, γ⟩ | ⟨I, i, _ | j, β⟩ | I
  · exact ⟨_, _, _, _, rfl⟩
  · obtain ⟨i, _, h⟩ := π.mem_ends (List.mem_of_mem_take h); simp [xc, hw] at h
  · rcases List.mem_cons.1 h with h | h
    · cases h
    · obtain ⟨i, _, h⟩ := π.mem_ends (List.mem_of_mem_drop h); simp [xc, hw] at h
  all_goals simp [kids] at h
/-- Digests are values (n' = n), every value is the start of some output, chains are not empty. -/
structure Wide where
  lift : Val → Out
  tr_lift : ∀ x, π.tr (lift x) = x
  dig_tr : π.dig = π.tr
  w_pos : 0 < π.w
  k_pos : 0 < π.k
variable {π} (W : π.Wide)
theorem gs_tr (V : Addr Γ → Out) (l α) : π.gs (fun T => W.lift (π.tr (V T))) l α = π.gs V l α := by
  simp only [gs, W.dig_tr, W.tr_lift]
theorem dgt_tr (V : Addr Γ → Out) (l α i) : π.dgt (fun T => W.lift (π.tr (V T))) l α i = π.dgt V l α i := by
  simp only [dgt, gs_tr, W.dig_tr, W.tr_lift]
noncomputable def ext (z : Γ) : MarkingChances.Ext π.absF (π.Tw z) Γ where
  lift := W.lift
  tr_lift := W.tr_lift
  hid_tr V := by
    funext c
    show π.hid (fun T => W.lift (π.tr ((V ∘ π.code) T))) _ = π.hid _ _
    rcases π.valC c with (_ | _ | _ | _ | _ | _) | _ | _ <;> simp only [hid, dgt_tr]
  hit_tr V T o h := by
    show π.hit (fun T => W.lift (π.tr ((V ∘ π.code) T))) T.1 (W.lift (π.tr o))
    replace h : π.hit (V ∘ π.code) T.1 o := h
    revert h
    rcases T.1 with _ | _ | _ | _ | _ | _ <;> simp only [hit, gs_tr, W.dig_tr, W.tr_lift] <;>
      first | exact id | exact fun h => ⟨fun e => by rw [h.2], h.2⟩
  tw T := ⟨⟨setc T.1 z, π.ok_setc T.2 z⟩, setc_setc _ _ _⟩
  ctr T := getc z T.1
  adr τ γ := ⟨setc τ.1.1 γ, π.ok_setc τ.1.2 γ⟩
  zero := z
  is4 τ := isdg τ.1.1
  adr_tw T := by rcases T with ⟨_ | _ | _ | _ | _ | _, hT⟩ <;> rfl
  tw_adr τ γ := Subtype.ext (Subtype.ext ((setc_setc _ _ _).trans τ.2))
  ctr_not4 T h := by
    rcases T with ⟨_ | _ | _ | _ | _ | _, hT⟩ <;> first | rfl | exact absurd ⟨_, _, _, rfl⟩ h
  kids_adr τ γ γ' := by rcases τ with ⟨⟨_ | _ | _ | _ | _ | _, hT⟩, _⟩ <;> rfl
  kid_not4 T T' h := (isdg_setc _ _).not.2 (π.kid_facts T.2 (π.mem_kidsF.1 h)).2.1
  star f := π.search.find? fun γ => π.win (f γ)
  hit_not4 V T o h1 h2 := by
    rw [← π.code_val T]
    rcases T with ⟨_ | _ | _ | _ | _ | _, hT⟩ <;> first | exact h2.2 | exact absurd ⟨_, _, _, rfl⟩ h1
  hit_4 V T o h1 h2 := by
    obtain ⟨T, hT⟩ := T
    obtain ⟨l, α, γ, rfl⟩ := (isdg_setc T z).1 h1
    obtain ⟨g, a, b⟩ := h2
    have e : ∀ γ, π.code (.dg l α γ) = ⟨.dg l α γ, hT⟩ := fun γ => π.code_ok (T := .dg l α γ) hT
    simp only [gs, Function.comp, e, W.dig_tr] at a b
    exact ⟨g, a, b⟩
  leaf_not4 := by
    rintro ⟨s, hs⟩ ⟨I, i, J, rfl⟩
    show ¬ isdg (setc (π.code (.fnode I i 0 J)).1 z)
    rw [π.code_ok (T := .fnode I i 0 J) ⟨hs.1, hs.2.1, Nat.zero_le _, hs.2.2⟩]; simp [isdg, setc]
  w := π.w
  cadr := π.cadr
  ch := π.chF
  dgt V s := match s.1 with
    | .start l α i => π.dgt (V ∘ π.code) l α i
    | _ => 0
  ch_iff T c p := by
    constructor
    · intro h
      obtain ⟨l, α, i, a, b⟩ := π.chF_some h
      obtain ⟨T, hT⟩ := T; obtain ⟨c, hc⟩ := c; cases a; cases b
      exact ⟨(by rintro ⟨_, _, _, e⟩; cases e), hT.2.2.2, (π.code_ok hT).symm⟩
    · rintro ⟨a, b, rfl⟩
      rcases c with ⟨⟨l, α, i⟩ | _, hc⟩
      · show π.chF (π.code (.chain l α i p)) = _
        rw [π.code_ok (T := .chain l α i p) ⟨hc.1, hc.2.1, hc.2.2, b⟩]; rfl
      · exact absurd ⟨_, _, _, rfl⟩ a
  ch_not4 T x h := by
    obtain ⟨l, α, i, a, b⟩ := π.chF_some (c := x.1) (p := x.2) h
    rw [isdg_setc, a]; simp [isdg]
  kids_ch T c p h := by
    obtain ⟨l, α, i, a, b⟩ := π.chF_some h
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
    · obtain ⟨l, α, i, b, _⟩ := π.chF_some b
      cases p with
      | zero => rfl
      | succ p => cases (π.kid_facts hT (π.mem_kidsF.1 a)).2.2 _ _ _ _ b; cases h
    · rcases s with ⟨_ | _, hs⟩
      · obtain ⟨_, _, _, _, e⟩ := π.kid_start W.w_pos (π.mem_kidsF.1 a); cases e; cases h
      · exact ⟨_, _, _, rfl⟩
  top_nch := rfl
  hid_inl V T := by
    constructor
    · intro h
      rcases T with ⟨_ | _ | _ | _ | _ | _, hT⟩ <;> first | exact h.elim | exact ⟨_, _, rfl, h.1⟩
    · rintro ⟨c, p, h, d⟩
      obtain ⟨l, α, i, a, b⟩ := π.chF_some h
      obtain ⟨T, hT⟩ := T; obtain ⟨c, hc⟩ := c; cases a; cases b
      exact ⟨d, hT.2.2.2⟩
  hid_inr V s := by
    rcases s with ⟨_ | _, hs⟩
    · exact ⟨.inr, fun h => h.elim (by rintro ⟨_, _, _, e⟩; cases e) id⟩
    · exact ⟨fun _ => .inl ⟨_, _, _, rfl⟩, fun _ => trivial⟩
  rk T := π.rk T.1
  rk_kids T T' h := (π.kid_facts T.2 (π.mem_kidsF.1 h)).1
  dgt_dep V V' T c p h g := by
    obtain ⟨l, α, i, a, b⟩ := π.chF_some h
    obtain ⟨T, hT⟩ := T; obtain ⟨c, hc⟩ := c; cases a; cases b
    refine π.dgt_congr (fun γ => ?_) i
    simp only [Function.comp, π.code_ok (T := .dg l α γ) ⟨hc.1, hc.2.1⟩]
    exact g _ rfl (by simp only [rk]; omega)

variable {U Seed K P O M R C : Type} [Inhabited Γ] [Inhabited Val]
local notation "t" => π.ty U Seed K P O M R Unit
/-- Fixed functions, named by address type; B9 serves types 9 and 10. H matters at addresses in range only. -/
structure Fns (π : Par Γ Val Out Val) (Seed K P O M R : Type) where
  B11 : Seed → K × K × P
  B9 : K → π.SecF → Val
  B12 : K → O × M → R
  H : P → π.AdF → List Val → Out
  H8 : P → R → Out → M → Out
variable (F : Fns π Seed K P O M R)
noncomputable def Fns.Hc (p : P) (T : Addr Γ) := F.H p (π.code T)
noncomputable def Fns.vk (s : Seed) : Out := π.vkOf F.Hc (F.B11 s).2.2 (π.extS (F.B9 (F.B11 s).1))
noncomputable def Fns.sign (s : Seed) (o : O) (m : M) : Option (P × R × π.Body) :=
  π.sign F.Hc F.H8 (F.B11 s).2.2 (π.extS (F.B9 (F.B11 s).1)) (F.B12 (F.B11 s).2.1 (o, m)) m
inductive GAns (π : Par Γ Val Out Val) (Seed P R : Type)
  | key (vk : Out) (p : P) | sig (σ : Option (P × R × π.Body)) | seed (s : Seed)
noncomputable def Fns.game (sd : U → Seed) : MarkingChances.Qry t → GAns π Seed P R
  | .pub u => .key (F.vk (sd u)) (F.B11 (sd u)).2.2
  | .sign u o m => .sig (F.sign (sd u) o m)
  | .corrupt u => .seed (sd u)
/-- A forger with coins in C: n queries, then an output. -/
structure Forger (π : Par Γ Val Out Val) (U Seed K P O M R C : Type) where
  adv : C → List (MarkingChances.Qry (π.ty U Seed K P O M R Unit) × GAns π Seed P R) → MarkingChances.Qry (π.ty U Seed K P O M R Unit)
  out : C → List (MarkingChances.Qry (π.ty U Seed K P O M R Unit) × GAns π Seed P R) → U × M × P × R × π.Body
  n : ℕ
variable (A : Forger π U Seed K P O M R C)
def Fns.Wins (c : C × (U → Seed)) : Prop :=
  let θ := run (A.adv c.1) (fun _ => F.game c.2) A.n
  let f := A.out c.1 θ
  π.Vf F.Hc F.H8 (F.vk (c.2 f.1)) f.2.1 f.2.2 ∧ ¬ asked θ (.corrupt f.1) ∧ ∀ o, ¬ asked θ (.sign f.1 o f.2.1)
noncomputable def down : MarkingChances.Ans t → GAns π Seed P R
  | .pub p vk _ => .key vk p
  | .sig p _ v r D => .sig (π.asm (U := U) (Seed := Seed) (K := K) (O := O) (M := M) (Msg := Unit) (.sig p v r D))
  | .seed s => .seed s
  | .stop => .sig none
theorem Fns.vkOf_eq (p S) : π.vkOf F.Hc p (π.extS S) = π.absF.tab (F.H p) S π.absF.top :=
  π.tab_val (F.H p) S ⟨_, π.ok_top⟩
noncomputable def setup (z : Γ) : MarkingChances.Setup t (π.Tw z) Γ (P × R × π.Body) C where
  A := π.absF
  X := ext W z
  B11 := F.B11
  B9 := F.B9
  B12 := F.B12
  H := F.H
  H8 x := F.H8 x.1 x.2.1 x.2.2.1 x.2.2.2
  vf := π.Vf F.Hc F.H8
  sp σ := σ.1
  sr σ := σ.2.1
  trc vk m σ := (π.VfT F.Hc F.H8 vk m σ).map (Prod.map π.code id)
  last vk m σ := ((π.VfT F.Hc F.H8 vk m σ).getLast?.map Prod.snd).getD []
  descent := by
    rintro p S m ⟨p', r, b⟩ h
    by_cases hp : p' = p
    · subst hp
      refine .inr (π.desc_val ?_ (π.descent (F.Hc p') b.raw (π.absF.tab (F.H p') S ∘ π.code) _ _ ?_))
      · rintro T x o ⟨a, b, c⟩; exact ⟨a, List.mem_map.2 ⟨_, b, rfl⟩, c⟩
      · rw [Function.comp, π.code_ok π.ok_top]; exact h
    · obtain ⟨x, a, _, c⟩ := π.vf_last _ _ _ _ h
      refine .inl ⟨hp, ?_⟩
      simp only [VfT, a, Option.map_some, Option.getD_some]
      rw [Fns.Hc, π.code_ok π.ok_top] at c; exact c
  s0 := ⟨.fors 0 0 0, by positivity, W.k_pos, by positivity⟩
  s0_F := ⟨_, _, _, rfl⟩
  adv c θ := A.adv c (θ.map (Prod.map id down))
  out c θ := A.out c (θ.map (Prod.map id down))
  n := A.n
omit [Inhabited Γ] [Inhabited Val] in
theorem signT_tr (V S D) : π.signT (fun T => W.lift (π.tr (V T))) S D = π.signT V S D := by
  have : π.graph.cell (fun T => W.lift (π.tr (V T))) S = π.graph.cell V S := by
    funext c; cases c
    · exact W.tr_lift _
    · rfl
  simp only [signT, gs_tr, dgt_tr, W.tr_lift, this]
theorem vk_setup (z s) : (setup W F A z).vk ((setup W F A z).mat1 (F.B11 s)) = F.vk s :=
  ((setup W F A z).vk_mat _ _ _).trans (F.vkOf_eq _ _).symm
theorem game_eq (z sd q) : F.game sd q = down ((setup W F A z).real sd q) := by
  cases q with
  | pub u => exact congrArg (GAns.key · _) (vk_setup W F A z _).symm
  | corrupt u => rfl
  | sign u o m =>
    refine congrArg GAns.sig (congrArg (Option.map _) (Eq.trans ?_ (π.signT_view _ _ _).symm))
    refine Eq.trans ?_ (signT_tr W (π.absF.tab (F.H _) _ ∘ π.code) _ _).symm
    show π.signT _ _ (F.H8 _ _ (F.vk _) _) = _
    rw [← vk_setup W F A z]
    apply signT_congr
    · intro T h1 _; rw [Function.comp, π.code_ok h1]; exact π.tab_val _ _ ⟨T, h1⟩
    · intros; rfl
theorem wins_iff (z c) : F.Wins A c ↔ (setup W F A z).Win c := by
  unfold Fns.Wins
  rw [run_map down (A.adv c.1) (fun _ => (setup W F A z).real c.2) _ A.n fun _ q => game_eq W F A z c.2 q]
  simp only [asked_map, ← vk_setup W F A z]; rfl
end HashSigs.Par
