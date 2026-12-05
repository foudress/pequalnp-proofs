import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150786_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [9, 1]⟩,
    ⟨.and, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150786_aux

theorem PEqualNP.Outside.L_meta_150786 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11565243845243305984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150786_aux.witness, PEqualNP.Outside.L_meta_150786_aux.basis, by decide, ?_⟩
  decide +kernel
