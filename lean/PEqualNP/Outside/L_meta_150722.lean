import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150722_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 1]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [9, 7]⟩,
    ⟨.and, [10, 0]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150722_aux

theorem PEqualNP.Outside.L_meta_150722 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153151201460398752 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_150722_aux.witness, PEqualNP.Outside.L_meta_150722_aux.basis, by decide, ?_⟩
  decide +kernel
