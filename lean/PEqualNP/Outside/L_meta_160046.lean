import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160046_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [9, 6]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160046_aux

theorem PEqualNP.Outside.L_meta_160046 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14973359408800337676 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_160046_aux.witness, PEqualNP.Outside.L_meta_160046_aux.basis, by decide, ?_⟩
  decide +kernel
