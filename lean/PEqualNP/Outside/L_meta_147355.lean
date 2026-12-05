import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147355_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.and, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147355_aux

theorem PEqualNP.Outside.L_meta_147355 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12582912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_147355_aux.witness, PEqualNP.Outside.L_meta_147355_aux.basis, by decide, ?_⟩
  decide +kernel
