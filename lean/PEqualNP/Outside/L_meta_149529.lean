import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149529_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [5, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149529_aux

theorem PEqualNP.Outside.L_meta_149529 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (265228239 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149529_aux.witness, PEqualNP.Outside.L_meta_149529_aux.basis, by decide, ?_⟩
  decide +kernel
