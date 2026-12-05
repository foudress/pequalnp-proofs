import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148216_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [4, 4]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.and, [10, 0]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148216_aux

theorem PEqualNP.Outside.L_meta_148216 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297791999077681322 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148216_aux.witness, PEqualNP.Outside.L_meta_148216_aux.basis, by decide, ?_⟩
  decide +kernel
