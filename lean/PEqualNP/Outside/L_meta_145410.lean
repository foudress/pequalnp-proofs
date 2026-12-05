import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145410_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 4]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145410_aux

theorem PEqualNP.Outside.L_meta_145410 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4957562467527740620 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_145410_aux.witness, PEqualNP.Outside.L_meta_145410_aux.basis, by decide, ?_⟩
  decide +kernel
