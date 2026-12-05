import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165261_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165261_aux

theorem PEqualNP.Outside.L_meta_165261 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689424458860165119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165261_aux.witness, PEqualNP.Outside.L_meta_165261_aux.basis, by decide, ?_⟩
  decide +kernel
