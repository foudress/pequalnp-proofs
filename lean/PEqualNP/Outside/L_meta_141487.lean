import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141487_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [8, 6]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141487_aux

theorem PEqualNP.Outside.L_meta_141487 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744000693993454 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141487_aux.witness, PEqualNP.Outside.L_meta_141487_aux.basis, by decide, ?_⟩
  decide +kernel
