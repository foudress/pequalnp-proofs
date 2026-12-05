import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157989_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_157989_aux

theorem PEqualNP.Outside.L_meta_157989 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085042135608913920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_157989_aux.witness, PEqualNP.Outside.L_meta_157989_aux.basis, by decide, ?_⟩
  decide +kernel
