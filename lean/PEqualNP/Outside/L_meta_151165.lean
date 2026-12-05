import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151165_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151165_aux

theorem PEqualNP.Outside.L_meta_151165 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727516357959840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_151165_aux.witness, PEqualNP.Outside.L_meta_151165_aux.basis, by decide, ?_⟩
  decide +kernel
