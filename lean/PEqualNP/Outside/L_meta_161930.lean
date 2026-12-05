import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161930_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 5]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 0]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_161930_aux

theorem PEqualNP.Outside.L_meta_161930 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (187647154891434 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_161930_aux.witness, PEqualNP.Outside.L_meta_161930_aux.basis, by decide, ?_⟩
  decide +kernel
