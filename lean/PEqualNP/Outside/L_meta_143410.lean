import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143410_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 2]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.and, [9, 1]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143410_aux

theorem PEqualNP.Outside.L_meta_143410 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14754017506561622016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143410_aux.witness, PEqualNP.Outside.L_meta_143410_aux.basis, by decide, ?_⟩
  decide +kernel
