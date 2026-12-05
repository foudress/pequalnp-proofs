import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158003_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [1, 4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158003_aux

theorem PEqualNP.Outside.L_meta_158003 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073524277488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158003_aux.witness, PEqualNP.Outside.L_meta_158003_aux.basis, by decide, ?_⟩
  decide +kernel
