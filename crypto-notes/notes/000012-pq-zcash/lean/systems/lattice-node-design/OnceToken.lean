/- The pad as a once-token.
A chain or view is a set of filings. 'pos' orders the filings of a chain, and 'pr' names the press that approved it. cl j = last height of index j; E = least index length. -/
namespace OnceTokens
structure Fil where
  pos : Nat
  pr : Nat
  tok : Nat × Nat   -- (id, era)
  t : Nat
  x : Nat
  j : Nat
  deriving DecidableEq
abbrev Chain := Fil → Prop
structure Par where
  E : Nat
  G : Nat
  Lam : Nat
  fin : Nat
  cl : Nat → Nat
  grow : ∀ j, cl j + E ≤ cl (j+1)
structure Press where
  view : Chain
  T : Nat
  dl : Nat
  toks : List (Nat × Nat)
/-- consensus rules and the facts (the range of dl - x; a filed pad is in the pressed mask) -/
structure Valid (P : Par) (H : Nat → Press) (C : Chain) : Prop where
  live_lo : ∀ f, C f → f.t ≤ f.x
  live_hi : ∀ f, C f → f.x < f.t + P.G
  idx : ∀ f, C f → f.x ≤ P.cl f.j
  dla : ∀ f, C f → f.x ≤ (H f.pr).dl
  dlb : ∀ f, C f → (H f.pr).dl < f.x + P.Lam
  inj : ∀ f g, C f → C g → f.pos = g.pos → f = g
  refile : ∀ f g, C f → C g → f.pos < g.pos → f.tok = g.tok → P.cl (f.j+1) < g.t
  mem : ∀ f, C f → f.tok ∈ (H f.pr).toks
/-- forks at most fin deep: C and the view agree at or below T - fin (the view may be stale) -/
def Agree (P : Par) (p : Press) (C : Chain) : Prop := ∀ f, f.t + P.fin ≤ p.T → (p.view f ↔ C f)
/-- Honesty: no filing in the view carries a token of the press, and the deadline condition (with one block of slack) -/
def Honest (P : Par) (p : Press) : Prop :=
  (∀ f, p.view f → f.tok ∉ p.toks) ∧ p.dl + P.fin ≤ p.T + P.E + 1
variable {P : Par} {H : Nat → Press} {C : Chain}

theorem window (v : Valid P H C) {f g} (hf : C f) (hg : C g) (o : f.pos < g.pos) (e : f.tok = g.tok) :
    f.x + P.E < g.t ∧ f.t + P.E < g.t := by
  have := v.refile f g hf hg o e; have := P.grow f.j; have := v.idx f hf; have := v.live_lo f hf; omega

theorem once_lt (v : Valid P H C) {f g} (hf : C f) (hg : C g) (o : f.pos < g.pos) (e : f.tok = g.tok)
    (a : Agree P (H g.pr) C) (h : Honest P (H g.pr)) : False := by
  have w := window v hf hg o e; have := v.live_lo g hg; have := v.dla g hg; have := h.2
  exact h.1 f ((a f (by omega)).2 hf) (e ▸ v.mem g hg)

/-- every mined filing of token k has an honest host whose view the chain extends up to fin -/
def Good (P : Par) (H : Nat → Press) (C : Chain) (k : Nat × Nat) : Prop :=
  ∀ f, C f → f.tok = k → Agree P (H f.pr) C ∧ Honest P (H f.pr)

theorem filed_once (v : Valid P H C) {f g} (hf : C f) (hg : C g) (e : f.tok = g.tok) (G : Good P H C f.tok) : f = g := by
  rcases Nat.lt_trichotomy f.pos g.pos with o | o | o
  · exact (once_lt v hf hg o e (G g hg e.symm).1 (G g hg e.symm).2).elim
  · exact v.inj f g hf hg o
  · exact (once_lt v hg hf o e.symm (G f hf rfl).1 (G f hf rfl).2).elim

/-- no host, view or clock: |dl - dl'| ≤ E - Lam + 1 (G does not enter) -/
theorem once_by_deadline (v : Valid P H C) {f g} (hf : C f) (hg : C g) (e : f.tok = g.tok)
    (a : (H g.pr).dl + P.Lam ≤ (H f.pr).dl + P.E + 1) (b : (H f.pr).dl + P.Lam ≤ (H g.pr).dl + P.E + 1) : f = g := by
  have := v.live_lo f hf; have := v.live_lo g hg; have := v.dla f hf; have := v.dla g hg
  have := v.dlb f hf; have := v.dlb g hg
  rcases Nat.lt_trichotomy f.pos g.pos with o | o | o
  · have := window v hf hg o e; omega
  · exact v.inj f g hf hg o
  · have := window v hg hf o e.symm; omega
/-- with the grid 64 | x+1, 64 | E the constant is E - Lam + 64 -/
theorem once_by_deadline_grid (v : Valid P H C) {f g} (hf : C f) (hg : C g) (e : f.tok = g.tok)
    (gf : (f.x+1) % 64 = 0) (gg : (g.x+1) % 64 = 0) (gE : P.E % 64 = 0)
    (a : (H g.pr).dl + P.Lam ≤ (H f.pr).dl + P.E + 64) (b : (H f.pr).dl + P.Lam ≤ (H g.pr).dl + P.E + 64) : f = g := by
  have := v.live_lo f hf; have := v.live_lo g hg; have := v.dla f hf; have := v.dla g hg
  have := v.dlb f hf; have := v.dlb g hg
  rcases Nat.lt_trichotomy f.pos g.pos with o | o | o
  · have := window v hf hg o e; omega
  · exact v.inj f g hf hg o
  · have := window v hg hf o e.symm; omega

/-- codes and eras, device only: xp - Om ≤ dl ≤ xp on both presses, Om ≤ E - Lam + 1 -/
theorem code_once (v : Valid P H C) {f g Om xp} (hf : C f) (hg : C g) (e : f.tok = g.tok) (om : Om + P.Lam ≤ P.E + 1)
    (a : xp ≤ (H f.pr).dl + Om ∧ (H f.pr).dl ≤ xp) (b : xp ≤ (H g.pr).dl + Om ∧ (H g.pr).dl ≤ xp) : f = g :=
  once_by_deadline v hf hg e (by omega) (by omega)
/-- Theorem 1: after a line with xp - Om ≤ dl, of any kind, no later line with dl ≤ xp is recorded (Om ≤ E - Lam) -/
theorem no_later_line (v : Valid P H C) {f g Om xp} (hf : C f) (hg : C g) (o : f.pos < g.pos) (e : f.tok = g.tok)
    (om : Om + P.Lam ≤ P.E) (a : xp ≤ (H f.pr).dl + Om) (b : (H g.pr).dl ≤ xp) : False := by
  have := (window v hf hg o e).1; have := v.live_lo g hg; have := v.dla g hg; have := v.dlb f hf; omega
/-- the read range of the honesty condition: a filing pressed with dl ≥ xp - Om lies above xp - Om - Lam - G -/
theorem code_read_range (v : Valid P H C) {f Om xp} (hf : C f) (a : xp ≤ (H f.pr).dl + Om) : xp < f.t + Om + P.Lam + P.G := by
  have := v.live_hi f hf; have := v.dlb f hf; omega
/-- any sequence of lengths, with E a lower bound -/
def clv (len : Nat → Nat) : Nat → Nat | 0 => len 0 - 1 | j+1 => clv len j + len (j+1)
theorem var_grow (len : Nat → Nat) (E : Nat) (h : ∀ j, E ≤ len j) (j : Nat) : clv len j + E ≤ clv len (j+1) := by
  have := h (j+1); simp [clv]; omega

/- examples at E = 4096, G = 128, Lam = 2048, fin = 128 -/
def P0 : Par := ⟨4096, 128, 2048, 128, fun j => (j+1)*4096 - 1, fun j => by omega⟩
def two (a b : Fil) : Chain := fun f => f = a ∨ f = b
def fa : Fil := ⟨0, 0, (7,0), 4095, 4095, 0⟩
def fb : Fil := ⟨1, 1, (7,0), 8192, 8255, 2⟩
def Hs (dl0 T1 : Nat) : Nat → Press := fun p =>
  if p = 0 then ⟨fun _ => False, 4000, dl0, [(7,0)]⟩ else ⟨fun _ => False, T1, 8255, [(7,0)]⟩
theorem valid_two (P : Par) (H : Nat → Press) (a b : Fil)
    (h1 : ∀ f ∈ [a,b], f.t ≤ f.x ∧ f.x < f.t + P.G ∧ f.x ≤ P.cl f.j ∧ f.x ≤ (H f.pr).dl ∧ (H f.pr).dl < f.x + P.Lam ∧ f.tok ∈ (H f.pr).toks)
    (h2 : ∀ f ∈ [a,b], ∀ g ∈ [a,b], (f.pos = g.pos → f = g) ∧ (f.pos < g.pos → f.tok = g.tok → P.cl (f.j+1) < g.t)) :
    Valid P H (two a b) := by
  have m : ∀ f, two a b f ↔ f ∈ [a,b] := by intro f; simp [two]
  exact ⟨fun f h => (h1 f ((m f).1 h)).1, fun f h => (h1 f ((m f).1 h)).2.1, fun f h => (h1 f ((m f).1 h)).2.2.1,
    fun f h => (h1 f ((m f).1 h)).2.2.2.1, fun f h => (h1 f ((m f).1 h)).2.2.2.2.1,
    fun f g h i => (h2 f ((m f).1 h) g ((m g).1 i)).1, fun f g h i => (h2 f ((m f).1 h) g ((m g).1 i)).2,
    fun f h => (h1 f ((m f).1 h)).2.2.2.2.2⟩
macro "chk" : tactic => `(tactic| exact valid_two _ _ _ _ (by decide) (by decide))
/-- once_by_deadline_grid is sharp: dl' - dl = E - Lam + 65 runs twice -/
theorem grid_sharp : Valid P0 (Hs 6142 0) (two fa fb) ∧ fa.tok = fb.tok ∧ fa ≠ fb ∧
    (Hs 6142 0 fb.pr).dl + P0.Lam = (Hs 6142 0 fa.pr).dl + P0.E + 65 ∧ (fa.x + 1) % 64 = 0 ∧ (fb.x + 1) % 64 = 0 :=
  ⟨by chk, by decide⟩
/-- with dl - x below 2E in place of Lam, two lines with the same deadline both run -/
theorem wide_range_twice : Valid { P0 with Lam := 8192 } (Hs 8255 0) (two fa fb) ∧ fa.tok = fb.tok ∧
    fa ≠ fb ∧ (Hs 8255 0 fa.pr).dl = 8255 ∧ (Hs 8255 0 fb.pr).dl = 8255 ∧ fa.t = 4095 ∧ fb.t = 8192 :=
  ⟨by chk, by decide⟩
/-- the deadline condition of Honest is needed: view agrees and shows no filing, dl = T + E - fin + 65, runs twice -/
theorem need_deadline_bound : Valid P0 (Hs 4223 4222) (two fa fb) ∧ Agree P0 (Hs 4223 4222 1) (two fa fb) ∧
    (∀ f, ¬ (Hs 4223 4222 1).view f) ∧ 8255 + 128 = 4222 + 4096 + 65 ∧ fa.tok = fb.tok ∧ fa ≠ fb := by
  refine ⟨by chk, ?_, fun _ h => h, by decide, rfl, by decide⟩
  intro f h; simp [Hs, P0] at *; rintro (rfl | rfl) <;> simp [fa, fb] at h
/-- non-vacuity: two honest presses, under tokens (7, 0) and (7, 1), the second reading the first -/
def ga : Fil := ⟨0, 0, (7,0), 100, 191, 0⟩
def gb : Fil := ⟨1, 1, (7,1), 240, 319, 0⟩
def Hn : Nat → Press := fun p =>
  if p = 0 then ⟨fun _ => False, 90, 319, [(7,0)]⟩ else ⟨fun f => f = ga, 230, 447, [(7,1)]⟩
theorem ag1 : Agree P0 (Hn 1) (two ga gb) := by
  intro f h; simp [Hn, P0, two] at *; rintro rfl; simp [gb] at h
theorem nonvac : Valid P0 Hn (two ga gb) ∧ (∀ k, Good P0 Hn (two ga gb) k) := by
  refine ⟨by chk, ?_⟩
  · rintro k f (rfl | rfl) -
    · exact ⟨by intro f h; simp [Hn, ga, P0] at h <;> omega, by simp [Honest, Hn, ga, P0]⟩
    · exact ⟨ag1, by simp [Honest, Hn, ga, gb, P0]⟩
#print axioms code_once
#print axioms no_later_line
#print axioms wide_range_twice
#print axioms code_read_range
#print axioms var_grow
#print axioms once_lt
#print axioms filed_once
#print axioms once_by_deadline
#print axioms once_by_deadline_grid
#print axioms grid_sharp
#print axioms need_deadline_bound
#print axioms nonvac
end OnceTokens
