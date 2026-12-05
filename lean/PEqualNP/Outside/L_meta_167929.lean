import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167929_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [9, 0]⟩,
    ⟨.and, [10, 5]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167929_aux

theorem PEqualNP.Outside.L_meta_167929 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153148999607517184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_167929_aux.witness, PEqualNP.Outside.L_meta_167929_aux.basis, by decide, ?_⟩
  decide +kernel
