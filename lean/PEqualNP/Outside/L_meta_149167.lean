import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149167_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149167_aux

theorem PEqualNP.Outside.L_meta_149167 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6293780476555427839 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_149167_aux.witness, PEqualNP.Outside.L_meta_149167_aux.basis, by decide, ?_⟩
  decide +kernel
