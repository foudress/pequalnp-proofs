import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169899_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [9, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_169899_aux

theorem PEqualNP.Outside.L_meta_169899 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16560332787663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_169899_aux.witness, PEqualNP.Outside.L_meta_169899_aux.basis, by decide, ?_⟩
  decide +kernel
