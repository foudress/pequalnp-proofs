import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164875_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164875_aux

theorem PEqualNP.Outside.L_meta_164875 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11746411489127539459 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_164875_aux.witness, PEqualNP.Outside.L_meta_164875_aux.basis, by decide, ?_⟩
  decide +kernel
