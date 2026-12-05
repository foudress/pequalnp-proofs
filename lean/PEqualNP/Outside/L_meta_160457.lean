import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160457_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 5]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.and, [3, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160457_aux

theorem PEqualNP.Outside.L_meta_160457 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14916149564758032384 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_160457_aux.witness, PEqualNP.Outside.L_meta_160457_aux.basis, by decide, ?_⟩
  decide +kernel
