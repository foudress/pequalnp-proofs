import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149990_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.or, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149990_aux

theorem PEqualNP.Outside.L_meta_149990 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446690265538219791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_149990_aux.witness, PEqualNP.Outside.L_meta_149990_aux.basis, by decide, ?_⟩
  decide +kernel
