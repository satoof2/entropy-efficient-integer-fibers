module

public import EntropyFiber.Multiply.Base
public import EntropyFiber.Multiply.Pair
public import EntropyFiber.Multiply.Stack
public import EntropyFiber.Multiply.Tape
public import EntropyFiber.Multiply.Emit
public import EntropyFiber.Multiply.Ripple
public import EntropyFiber.Multiply.Normalize
public import EntropyFiber.Multiply.Interface
public import EntropyFiber.Multiply.Chunk
public import EntropyFiber.Multiply.Residue
public import EntropyFiber.Multiply.Rows
public import EntropyFiber.Multiply.Butterfly
public import EntropyFiber.Multiply.Merge
public import EntropyFiber.Multiply.FFT
public import EntropyFiber.Multiply.Digits
public import EntropyFiber.Multiply.Carry
public import EntropyFiber.Multiply.Inverse
public import EntropyFiber.Multiply.Weave
public import EntropyFiber.Multiply.Batch
public import EntropyFiber.Multiply.Pointwise
public import EntropyFiber.Multiply.Layer
public import EntropyFiber.Multiply.School
public import EntropyFiber.Multiply.Capacity
public import EntropyFiber.Multiply.Engine
public import EntropyFiber.Multiply.Unsigned
public import EntropyFiber.Multiply.Fast
public import EntropyFiber.Multiply.Bounds
public import EntropyFiber.Multiply.Shift

/-!
# Fixed-program multiplication on binary stacks

The two signed words start in registers 1 and 2. `EntropyFiber.Multiply.program`
returns their canonical product in register 0 and clears the work registers.
`program_soft` uses the combined input length, while `program_nbits` bounds the
two lengths separately. `affordable` provides the compositional machine contract.

* `Base` proves exact recovery in the Fermat rings and the cost recurrence.
* `Stack` and `Tape` implement calls and bit transfers with preserved suffixes.
* `Digits`, `FFT`, `Carry` and `Inverse` implement both directions of the transform.
* `Pointwise` and `Layer` account for the scalar calls and all surrounding work.
* `Engine` discharges the recurrence. `Unsigned` and `Fast` implement the external
  interface including the input-length measurement and sign normalization.
-/
