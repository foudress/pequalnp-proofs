import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147290_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.not, [2]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.and, [10, 6]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147290_aux

theorem PEqualNP.Outside.L_meta_147290 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085097073369743360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147290_aux.witness, PEqualNP.Outside.L_meta_147290_aux.basis, by decide, ?_⟩
  decide +kernel
