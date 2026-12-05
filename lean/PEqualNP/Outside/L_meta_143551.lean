import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143551_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 2]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.and, [9, 6]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143551_aux

theorem PEqualNP.Outside.L_meta_143551 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223372036854775808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143551_aux.witness, PEqualNP.Outside.L_meta_143551_aux.basis, by decide, ?_⟩
  decide +kernel
