import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158365_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.and, [10, 3]⟩,
    ⟨.or, [9, 11]⟩,
    ⟨.and, [12, 10]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158365_aux

theorem PEqualNP.Outside.L_meta_158365 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18437136395073801420 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_158365_aux.witness, PEqualNP.Outside.L_meta_158365_aux.basis, by decide, ?_⟩
  decide +kernel
