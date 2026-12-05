import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158198_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 0]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158198_aux

theorem PEqualNP.Outside.L_meta_158198 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446518676974351104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_158198_aux.witness, PEqualNP.Outside.L_meta_158198_aux.basis, by decide, ?_⟩
  decide +kernel
