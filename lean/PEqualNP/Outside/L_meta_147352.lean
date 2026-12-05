import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147352_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.not, [0]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147352_aux

theorem PEqualNP.Outside.L_meta_147352 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1427199249 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_147352_aux.witness, PEqualNP.Outside.L_meta_147352_aux.basis, by decide, ?_⟩
  decide +kernel
