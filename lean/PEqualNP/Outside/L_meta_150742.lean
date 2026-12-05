import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150742_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [3, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150742_aux

theorem PEqualNP.Outside.L_meta_150742 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158698419739207680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_150742_aux.witness, PEqualNP.Outside.L_meta_150742_aux.basis, by decide, ?_⟩
  decide +kernel
