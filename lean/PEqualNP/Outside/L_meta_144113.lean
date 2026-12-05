import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144113_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144113_aux

theorem PEqualNP.Outside.L_meta_144113 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216212550080067720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_144113_aux.witness, PEqualNP.Outside.L_meta_144113_aux.basis, by decide, ?_⟩
  decide +kernel
