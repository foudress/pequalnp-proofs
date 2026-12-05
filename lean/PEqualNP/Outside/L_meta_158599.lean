import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158599_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158599_aux

theorem PEqualNP.Outside.L_meta_158599 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9799973530069158912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_158599_aux.witness, PEqualNP.Outside.L_meta_158599_aux.basis, by decide, ?_⟩
  decide +kernel
