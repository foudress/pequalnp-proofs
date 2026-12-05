import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165792_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 3]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [9, 0]⟩,
    ⟨.or, [10, 2]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165792_aux

theorem PEqualNP.Outside.L_meta_165792 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742952723086074 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165792_aux.witness, PEqualNP.Outside.L_meta_165792_aux.basis, by decide, ?_⟩
  decide +kernel
