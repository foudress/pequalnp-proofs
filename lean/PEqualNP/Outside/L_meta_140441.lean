import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140441_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.or, [6, 6]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140441_aux

theorem PEqualNP.Outside.L_meta_140441 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14612714913291487946 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_140441_aux.witness, PEqualNP.Outside.L_meta_140441_aux.basis, by decide, ?_⟩
  decide +kernel
