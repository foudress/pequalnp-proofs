import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149432_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [5]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149432_aux

theorem PEqualNP.Outside.L_meta_149432 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348813936591667 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149432_aux.witness, PEqualNP.Outside.L_meta_149432_aux.basis, by decide, ?_⟩
  decide +kernel
