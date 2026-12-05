import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141614_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141614_aux

theorem PEqualNP.Outside.L_meta_141614 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14920368394296413184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_141614_aux.witness, PEqualNP.Outside.L_meta_141614_aux.basis, by decide, ?_⟩
  decide +kernel
