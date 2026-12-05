import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147991_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147991_aux

theorem PEqualNP.Outside.L_meta_147991 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148926419360546815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147991_aux.witness, PEqualNP.Outside.L_meta_147991_aux.basis, by decide, ?_⟩
  decide +kernel
