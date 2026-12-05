import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151410_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151410_aux

theorem PEqualNP.Outside.L_meta_151410 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743665687654560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_151410_aux.witness, PEqualNP.Outside.L_meta_151410_aux.basis, by decide, ?_⟩
  decide +kernel
