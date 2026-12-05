import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150375_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [3, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150375_aux

theorem PEqualNP.Outside.L_meta_150375 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18431262713763659712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_150375_aux.witness, PEqualNP.Outside.L_meta_150375_aux.basis, by decide, ?_⟩
  decide +kernel
