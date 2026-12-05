import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150960_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [9, 5]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150960_aux

theorem PEqualNP.Outside.L_meta_150960 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072275143168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_150960_aux.witness, PEqualNP.Outside.L_meta_150960_aux.basis, by decide, ?_⟩
  decide +kernel
