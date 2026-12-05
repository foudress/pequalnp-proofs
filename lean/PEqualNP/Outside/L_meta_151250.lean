import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151250_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.or, [10, 1]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151250_aux

theorem PEqualNP.Outside.L_meta_151250 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723555195321597 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_151250_aux.witness, PEqualNP.Outside.L_meta_151250_aux.basis, by decide, ?_⟩
  decide +kernel
